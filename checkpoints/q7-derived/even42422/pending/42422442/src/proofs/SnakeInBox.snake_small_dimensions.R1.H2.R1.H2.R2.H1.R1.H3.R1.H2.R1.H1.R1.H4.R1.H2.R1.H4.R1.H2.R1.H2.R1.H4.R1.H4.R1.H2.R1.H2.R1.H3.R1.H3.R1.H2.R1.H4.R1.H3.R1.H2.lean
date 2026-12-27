import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s25573 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123151745310736) (lf 57349) (lf 57349)) (node (lf 90671650296583557193433100) (lf 131948912230416) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306155323589) (lf 7822338327135587500096) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194609) (lf 8707655914397899292686) (lf 7584194609) (lf 7584194609))) (node (node (lf 109960357789828) (lf 900818886352986164) (lf 109960357789828) (lf 109960357789828)) (node (lf 1482805) (lf 1008892084881047580) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 1044912086343442444) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195139) (lf 7969786155846221561878) (lf 3195139) (lf 3195139))) (node (node (lf 14161436819) (lf 1135017065582231619) (lf 14161436819) (lf 14161436819)) (node (lf 4362575901) (lf 9298239971626505338924) (lf 4362575901) (lf 4362575901)) (node (lf 6510321741) (lf 9002749773083725561864) (lf 6510321741) (lf 6510321741)) (node (lf 3473719) (lf 7969930279830390702118) (lf 3473719) (lf 3473719))) (node (node (lf 1351843) (lf 94563234840592) (lf 1351843) (lf 1351843)) (node (lf 13356253318) (lf 9298023803242437673012) (lf 13356253318) (lf 13356253318)) (node (lf 7047274567) (lf 7305649320498383061004) (lf 7047274567) (lf 7047274567)) (lf 3473761))) (node (node (node (lf 1335443) (lf 864780749122306076) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 9297933718055750565916) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 1135012667535835200) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727329169461) (lf 6124994653782087483412) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 42334217805837) (lf 109955995164726) (lf 42334217805837) (lf 42334217805837)) (node (lf 103916265447589) (lf 783720898934194220) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834406084) (lf 828753594659684379) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3375377) (lf 8560262110191096102934) (lf 3375377) (lf 3375377))) (node (node (lf 954862087049461892) (lf 123158389325902) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980091053) (lf 1008901980485500974) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 8707691939896383438856) (lf 16980353229) (lf 16980353229)) (node (lf 3522881) (lf 8560262124484747264048) (lf 3522881) (lf 3522881))) (node (node (lf 125906229502117) (lf 864790088797028368) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166948361) (lf 8265096207105371308084) (lf 48933166948361) (lf 48933166948361)) (node (lf 1974505) (lf 7969786150348663422988) (lf 1974505) (lf 1974505)) (lf 3195245))) (node (node (node (lf 11074084997) (lf 1008895937198424092) (lf 11074084997) (lf 11074084997)) (node (lf 11745452175) (lf 8264952078723155656732) (lf 11745452175) (lf 11745452175)) (node (lf 53331750412305) (lf 112155958034508) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007273) (lf 7305703368091958116372) (lf 2007273) (lf 2007273))) (node (node (lf 43431850270727) (lf 900825489529700416) (lf 43431850270727) (lf 43431850270727)) (node (lf 11437260579666835947542) (lf 1008900880973873196) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 53332287348821) (lf 7305541231908302716936) (lf 53332287348821) (lf 53332287348821)) (node (lf 3490077) (lf 8560081973902582349860) (lf 3490077) (lf 3490077))) (node (node (lf 5973155861) (lf 131948912230467) (lf 5973155861) (lf 5973155861)) (node (lf 614467) (lf 918829987267182638) (lf 614467) (lf 614467)) (node (lf 942181) (lf 8707908112678497615880) (lf 942181) (lf 942181)) (node (lf 3375437) (lf 8560262128882793775160) (lf 3375437) (lf 3375437))) (node (node (lf 15637733513) (lf 131948911968272) (lf 15637733513) (lf 15637733513)) (node (lf 119311039013001) (lf 1135012667535654966) (lf 119311039013001) (lf 119311039013001)) (node (lf 139104396091627) (lf 8560181039900245147660) (lf 139104396091627) (lf 139104396091627)) (lf 3473789))) (node (node (node (lf 9597689991) (lf 94563771899948) (lf 9597689991) (lf 9597689991)) (node (lf 11216124835161333678096) (lf 9298023790048298139676) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132506252353741) (lf 131948912230478) (lf 132506252353741) (lf 132506252353741)) (node (lf 8389566525) (lf 7969930269934786052116) (lf 8389566525) (lf 8389566525))) (node (node (lf 44531361882121) (lf 1135012667535679552) (lf 44531361882121) (lf 44531361882121)) (node (lf 499755) (lf 918828887755554860) (lf 499755) (lf 499755)) (node (lf 1007709) (lf 8559955857719852957704) (lf 1007709) (lf 1007709)) (node (lf 3506477) (lf 7969930278730879074340) (lf 3506477) (lf 3506477))) (node (node (lf 10537312397) (lf 85765531074576) (lf 10537312397) (lf 10537312397)) (node (lf 117111478853765) (lf 9298167915131978907694) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852630117) (lf 6789068428839538032652) (lf 7852630117) (lf 7852630117)) (node (lf 3359063) (lf 8560262136579375169606) (lf 3359063) (lf 3359063))) (node (node (lf 1400875) (lf 112155421147152) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 138546787237942) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298240007368016167116) (lf 8559955861018387841038) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 105557613084688)))) (node (node (node (node (lf 1106053) (lf 131954482479120) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307602444) (lf 1135039055815114768) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306960629957) (lf 9298077853035035983936) (lf 130306960629957) (lf 130306960629957)) (node (lf 7583965233) (lf 7305793436785970806798) (lf 7583965233) (lf 7583965233))) (node (node (lf 9597722763) (lf 954862087988478004) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412517) (lf 8265096193911231774748) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762089264516544363790356) (lf 738668412469018638) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3449251) (lf 7231952421693516349462) (lf 3449251) (lf 3449251))) (node (node (lf 5704491029) (lf 954875276826345539) (lf 5704491029) (lf 5704491029)) (node (lf 8389107765) (lf 7527082325669036064814) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 7231916385199915925512) (lf 8389369941) (lf 8389369941)) (node (lf 3359035) (lf 7969822198936891752496) (lf 3359035) (lf 3359035))) (node (node (lf 1351717) (lf 1080958476085461008) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 8265042163909842763828) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040712) (lf 8707601870102859120652) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3162467))) (node (node (node (lf 872488965) (lf 900827138327379996) (lf 872488965) (lf 872488965)) (node (lf 25841409253391) (lf 7527055294175667142684) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322785372643846045710) (lf 7822338331533634011208) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 13724904574675183108148) (lf 7674521155976508391444) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 95118293049477) (lf 116553870237750) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322458773) (lf 810742494550982700) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 891813885987192859) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3490065) (lf 9003056025554968707094) (lf 3490065) (lf 3490065))) (node (node (lf 5838659603) (lf 138551552344142) (lf 5838659603) (lf 5838659603)) (node (lf 4362592303) (lf 7527136368864564609070) (lf 4362592303) (lf 4362592303)) (node (lf 6510338127) (lf 8560172030501967134728) (lf 6510338127) (lf 6510338127)) (node (lf 3260741) (lf 7305793459875714990136) (lf 3260741) (lf 3260741))) (node (node (lf 30239724199943) (lf 954862082686615568) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729796874249) (lf 1080962874132316212) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941739) (lf 7231952416195958210572) (lf 1941739) (lf 1941739)) (lf 3482023))) (node (node (node (lf 11074183301) (lf 1080953531236483100) (lf 11074183301) (lf 11074183301)) (node (lf 35737416622125) (lf 900805692213346332) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535388905489) (lf 954875276960628812) (lf 44535388905489) (lf 44535388905489)) (node (lf 1908921) (lf 9002803822876323872788) (lf 1908921) (lf 1908921))) (node (node (lf 9961593089371192508422) (lf 105558351306816) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1515577) (lf 864785691690139692) (lf 1515577) (lf 1515577)) (node (lf 5973401673) (lf 8707493781512778776584) (lf 5973401673) (lf 5973401673)) (node (lf 3227941) (lf 7305739405685070168100) (lf 3227941) (lf 3227941))) (node (node (lf 1261056277933637652) (lf 138551552344150) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1663171) (lf 95663283617838) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 6051171644292049518604) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3539277) (lf 9003056044246666379320) (lf 3539277) (lf 3539277))) (node (node (lf 12416491657) (lf 105558351282192) (lf 12416491657) (lf 12416491657)) (node (lf 8560226109437932765320) (lf 109956934729782) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127639725) (lf 8707800028486463782924) (lf 139104127639725) (lf 139104127639725)) (lf 3244417))) (node (node (node (lf 10134610055) (lf 1080958479508570156) (lf 10134610055) (lf 10134610055)) (node (lf 16174686383) (lf 900805693153017884) (lf 16174686383) (lf 16174686383)) (node (lf 131956429430988) (lf 1135039055815114830) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104597278908) (lf 8707908119275567382548) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 10035389073414974177288) (lf 109956397858883) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 516123) (lf 954857684640317484) (lf 516123) (lf 516123)) (node (lf 1007711) (lf 6789077433839769534472) (lf 1007711) (lf 1007711)) (node (lf 3440943) (lf 8560262117887677497380) (lf 3440943) (lf 3440943))) (node (node (lf 14832345229) (lf 85767141687312) (lf 14832345229) (lf 14832345229)) (node (lf 7822338331541218279556) (lf 98961281433652) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564517) (lf 7969660049559096819724) (lf 7852564517) (lf 7852564517)) (node (lf 3490135) (lf 8560262142076933308496) (lf 3490135) (lf 3490135))) (node (node (lf 15772000427) (lf 1080976068271767568) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947140) (lf 138546787303478) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298226494919463764140) (lf 6789140487533087719438) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 112161125400592)))) (node (node (node (node (lf 1597573) (lf 774708756574732316) (lf 1597573) (lf 1597573)) (node (lf 103915728511117) (lf 7084324429206577840156) (lf 103915728511117) (lf 103915728511117)) (node (lf 8117504253868195217548) (lf 1080969471202017344) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177905) (lf 7969885230639977381902) (lf 16175177905) (lf 16175177905))) (node (node (lf 1155085) (lf 1008905279020490804) (lf 1155085) (lf 1155085)) (node (lf 93089501971846011145191444) (lf 1080949679992782876) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470319301) (lf 972858889278283796) (lf 134704470319301) (lf 134704470319301)) (node (lf 3383707) (lf 7674728322658879438870) (lf 3383707) (lf 3383707))) (node (node (lf 117108525670547) (lf 1008918473160097859) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559221) (lf 8264952088618760306734) (lf 12953559221) (lf 12953559221)) (node (lf 8389369885) (lf 8560081958509419560968) (lf 8389369885) (lf 8389369885)) (node (lf 3506491) (lf 7305793455477668479024) (lf 3506491) (lf 3506491))) (node (node (lf 10773348923200854310916) (lf 864786790262095888) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453641) (lf 7822338320538517733428) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621357445551800392) (lf 7305658327697637818380) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3178857))) (node (node (node (lf 1409392645) (lf 107212853329948) (lf 1409392645) (lf 1409392645)) (node (lf 11142112670088899674126) (lf 8855220867485170778140) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 1712209) (lf 8855392028460266979400) (lf 1712209) (lf 1712209)) (node (lf 16980549813) (lf 6493992585651732906004) (lf 16980549813) (lf 16980549813))) (node (node (lf 774704907278172292) (lf 123151745310774) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002839869819446395028) (lf 810742496161595436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 1044943973456347206) (lf 48934106488855) (lf 48934106488855)) (node (lf 3424537) (lf 7305658340891777351716) (lf 3424537) (lf 3424537))) (node (node (lf 1543675913) (lf 1008922877850550356) (lf 1543675913) (lf 1543675913)) (node (lf 4362575921) (lf 8265006131814288850990) (lf 4362575921) (lf 4362575921)) (node (lf 6510288977) (lf 8707754990291166740488) (lf 6510288977) (lf 6510288977)) (node (lf 3211591) (lf 8707746009480191049784) (lf 3211591) (lf 3211591))) (node (node (lf 10847144912192639614982) (lf 1135006070465789968) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128106595147973) (lf 9298239976024551850036) (lf 128106595147973) (lf 128106595147973)) (node (lf 59930564993069) (lf 8560117989505461846028) (lf 59930564993069) (lf 59930564993069)) (lf 3252619))) (node (node (node (lf 2617319431) (lf 1134992876326379548) (lf 2617319431) (lf 2617319431)) (node (lf 62126769446959) (lf 1008892084880850972) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192777) (lf 1080976068271849548) (lf 62128917192777) (lf 62128917192777)) (node (lf 15638143161) (lf 8707691946493453205524) (lf 15638143161) (lf 15638143161))) (node (node (lf 95667109314694) (lf 105558888177728) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362543157) (lf 9298023798844391161900) (lf 4362543157) (lf 4362543157)) (node (lf 123709622493385) (lf 7969633025762309292040) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162407) (lf 7305793448880598712356) (lf 3162407) (lf 3162407))) (node (node (lf 221203) (lf 1135030262339436640) (lf 221203) (lf 221203)) (node (lf 97926681115943860034904130) (lf 954858784286212142) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925315) (lf 7674485122781442850828) (lf 1925315) (lf 1925315)) (node (lf 3490127) (lf 8707755023276515573828) (lf 3490127) (lf 3490127))) (node (node (lf 15637815433) (lf 1080969471201902608) (lf 15637815433) (lf 15637815433)) (node (lf 1663051) (lf 112155421147190) (lf 1663051) (lf 1663051)) (node (lf 132507057823917) (lf 9002983962463372509196) (lf 132507057823917) (lf 132507057823917)) (lf 94568939094032))) (node (node (node (lf 13355901063) (lf 95663283527726) (lf 13355901063) (lf 13355901063)) (node (lf 16174817457) (lf 918820091125661724) (lf 16174817457) (lf 16174817457)) (node (lf 5839167571) (lf 9298239993616737894484) (lf 5839167571) (lf 5839167571)) (node (lf 8389533761) (lf 7305649325995941199894) (lf 8389533761) (lf 8389533761))) (node (node (lf 1204243) (lf 954873085252239432) (lf 1204243) (lf 1204243)) (node (lf 94905178124558540946620442) (lf 954857684774584364) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 614427) (lf 7969669054559328321544) (lf 614427) (lf 614427)) (node (lf 3244337) (lf 6789194543922755797030) (lf 3244337) (lf 3244337))) (node (node (lf 1228942) (lf 1080949679992307728) (lf 1228942) (lf 1228942)) (node (lf 1630279) (lf 1135006070465806388) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 6493929530858903093260) (lf 15638241477) (lf 15638241477)) (lf 3440987)) (node (node (lf 1417261) (lf 123151745400848) (lf 1417261) (lf 1417261)) (node (lf 100344827939107644646129676) (lf 7527172407557188288576) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1974447) (lf 7969732108252646506510) (lf 1974447) (lf 1974447)) (lf 5235040272)))) (node (node (node (node (lf 1597575) (lf 810733699330375708) (lf 1597575) (lf 1597575)) (node (lf 8707655931444491223180) (lf 7822194192156302082076) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898083468) (lf 8855392024062220468288) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1085497268139327664) (lf 8560262105793049591822) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 42332338626565) (lf 1135006073083625524) (lf 42332338626565) (lf 42332338626565)) (node (lf 101716973740181) (lf 9298239962830412316700) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704738771093) (lf 936838887815544859) (lf 134704738771093) (lf 134704738771093)) (node (lf 3457291) (lf 7969885235038023893014) (lf 3457291) (lf 3457291))) (node (node (lf 117110136283269) (lf 1135019264605519939) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685058221) (lf 900815587817996334) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 7305739390291907379208) (lf 15101304989) (lf 15101304989)) (node (lf 3408193) (lf 8560181059691454447664) (lf 3408193) (lf 3408193))) (node (node (lf 15369347237) (lf 1008901980485435408) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852101) (lf 9298077846437966217268) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175145189) (lf 6789194529629104635916) (lf 16175145189) (lf 16175145189)) (lf 3309929))) (node (node (node (lf 4630683653) (lf 89620667351068) (lf 4630683653) (lf 4630683653)) (node (lf 97318524477583) (lf 7379508363183486566428) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750412361) (lf 1135017065582346312) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104664461525) (lf 8560027921910960783380) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 918828892453707908) (lf 131954482479158) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 31339772698647) (lf 9297969755648862617644) (lf 31339772698647) (lf 31339772698647)) (node (lf 12617969311018801217558) (lf 6051162634893771505672) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3375389) (lf 7231916400593078714404) (lf 3375389) (lf 3375389))) (node (node (lf 5972877321) (lf 123156241842262) (lf 5972877321) (lf 5972877321)) (node (lf 12953559217) (lf 900815588757667886) (lf 12953559217) (lf 12953559217)) (node (lf 15101305041) (lf 9002947931467330224136) (lf 15101305041) (lf 15101305041)) (node (lf 3375433) (lf 9002902921859335503928) (lf 3375433) (lf 3375433))) (node (node (lf 11208532105) (lf 5234933776) (lf 11208532105) (lf 11208532105)) (node (lf 128107132035269) (lf 954868679756480566) (lf 128107132035269) (lf 128107132035269)) (node (lf 59930162339885) (lf 7969876222341210996748) (lf 59930162339885) (lf 59930162339885)) (lf 3375485))) (node (node (node (lf 4764852231) (lf 900814494413422636) (lf 4764852231) (lf 4764852231)) (node (lf 62125695672337) (lf 7527136358968959959068) (lf 62125695672337) (lf 62125695672337)) (node (lf 101553901283135817486237712) (lf 9298239989218691383372) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1007723) (lf 8560172037099036901396) (lf 1007723) (lf 1007723))) (node (node (lf 26939175854089) (lf 1080969474624847936) (lf 26939175854089) (lf 26939175854089)) (node (lf 1515701) (lf 8265042159511796252716) (lf 1515701) (lf 1515701)) (node (lf 123159866671304) (lf 7231790284410349322248) (lf 123159866671304) (lf 123159866671304)) (node (lf 3326247) (lf 7674737337554715590692) (lf 3326247) (lf 3326247))) (node (node (lf 10478164980977407000588) (lf 1135039055815114819) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681115943859833552900) (lf 1008901980485763118) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 5534689831825006821388) (lf 7315726437) (lf 7315726437)) (node (lf 3293521) (lf 8707836088069808390212) (lf 3293521) (lf 3293521))) (node (node (lf 1044931881714614408) (lf 954873077803057168) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 13758980235) (lf 1135019264605519926) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590605) (lf 6493920524759159963662) (lf 139104127590605) (lf 139104127590605)) (lf 10939187216))) (node (node (node (lf 4899086345) (lf 98966985687092) (lf 4899086345) (lf 4899086345)) (node (lf 7717953587) (lf 8855355975473992138780) (lf 7717953587) (lf 7717953587)) (node (lf 116562394103954) (lf 9298240000213807661152) (lf 116562394103954) (lf 116562394103954)) (node (lf 211114554949696) (lf 6494001593950499291158) (lf 211114554949696) (lf 211114554949696))) (node (node (lf 12013707411) (lf 1008916280780783688) (lf 12013707411) (lf 12013707411)) (node (lf 12617924778) (lf 1080958476085805100) (lf 12617924778) (lf 12617924778)) (node (lf 1728715) (lf 7674584199774221926408) (lf 1728715) (lf 1728715)) (node (lf 3506485) (lf 9002839861568947552294) (lf 3506485) (lf 3506485))) (node (node (lf 15101075613) (lf 94561624227856) (lf 15101075613) (lf 15101075613)) (node (lf 98531217821732469624815622) (lf 7822284277342989189172) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 6125057699778824273932) (lf 16443547845) (lf 16443547845)) (lf 3318163)) (node (node (lf 59926672416805) (lf 1008922871206674448) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886871749) (lf 8265042170506912530496) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584194665) (lf 6789194530728616263694) (lf 7584194665) (lf 7584194665)) (lf 116561319460880))))) (node (node (node (node (node (lf 90117) (lf 123158389325840) (lf 90117) (lf 90117)) (node (lf 90673421238059478307651620) (lf 138546787303440) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724033677) (lf 918839882871832640) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584161873) (lf 7674674275065304383502) (lf 7584161873) (lf 7584161873))) (node (node (lf 1138699) (lf 918833290969448500) (lf 1138699) (lf 1138699)) (node (lf 31339638579237) (lf 1080949679992717340) (lf 31339638579237) (lf 31339638579237)) (node (lf 51132995510293) (lf 1044912087619141644) (lf 51132995510293) (lf 51132995510293)) (node (lf 3219847) (lf 8560081966206000955414) (lf 3219847) (lf 3219847))) (node (node (lf 1220629) (lf 1135017070347386952) (lf 1220629) (lf 1220629)) (node (lf 8389140541) (lf 810743594062610478) (lf 8389140541) (lf 8389140541)) (node (lf 8389402717) (lf 7305658325498614562824) (lf 8389402717) (lf 8389402717)) (node (lf 3506487) (lf 8707800042780114944038) (lf 3506487) (lf 3506487))) (node (node (lf 1368227) (lf 954857684640038928) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 7527172400960118521908) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 7674584201973245181964) (lf 7047274535) (lf 7047274535)) (lf 3490145))) (node (node (node (lf 1597587) (lf 864776894858919964) (lf 1597587) (lf 1597587)) (node (lf 26941189349415) (lf 6641611578635998052380) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232104501263) (lf 8855446067257749012544) (lf 52232104501263) (lf 52232104501263)) (node (lf 64328208916533) (lf 6493929535256949604372) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 81000834017446539126980612) (lf 112155286855734) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103916265447573) (lf 8264925065921484406828) (lf 103916265447573) (lf 103916265447573)) (node (lf 8117540287063797563540) (lf 828759092217905179) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3408145) (lf 8707836062781040951318) (lf 3408145) (lf 3408145))) (node (node (lf 7822230220957683957892) (lf 131948912164931) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16980091037) (lf 1080959575597170734) (lf 16980091037) (lf 16980091037)) (node (lf 14832738461) (lf 7305793433487435923464) (lf 14832738461) (lf 14832738461)) (node (lf 3547567) (lf 8707836077074692112432) (lf 3547567) (lf 3547567))) (node (node (lf 125906229436549) (lf 900818886352863248) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259970569) (lf 8855392017465150701620) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145161) (lf 8560081960708442816524) (lf 16175145161) (lf 16175145161)) (lf 3244397))) (node (node (node (lf 13221568645) (lf 1008892084880957468) (lf 13221568645) (lf 13221568645)) (node (lf 11745419407) (lf 8855247889082935050268) (lf 11745419407) (lf 11745419407)) (node (lf 62127843434513) (lf 1008918473160114252) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007257) (lf 7674638249566820237332) (lf 2007257) (lf 2007257))) (node (node (lf 43433863553039) (lf 900825483422752832) (lf 43433863553039) (lf 43433863553039)) (node (lf 11437233557518980268054) (lf 1080958476085542956) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 48934106603593) (lf 7674476113383164837896) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522845) (lf 8707655926492527198244) (lf 3522845) (lf 3522845))) (node (node (lf 5973155849) (lf 131954482479190) (lf 5973155849) (lf 5973155849)) (node (lf 680003) (lf 8265060175009817395246) (lf 680003) (lf 680003)) (node (lf 827459) (lf 9003056017858387312648) (lf 827459) (lf 827459)) (node (lf 3391821) (lf 8707836081472738623544) (lf 3391821) (lf 3391821))) (node (node (lf 12416589989) (lf 138546787041296) (lf 12416589989) (lf 12416589989)) (node (lf 128107132035209) (lf 918844280247222326) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057873101) (lf 8707754992490189996044) (lf 132507057873101) (lf 132507057873101)) (lf 3506557))) (node (node (node (lf 10134560903) (lf 1008900885470511148) (lf 10134560903) (lf 10134560903)) (node (lf 11879702701) (lf 7527172387765978988572) (lf 11879702701) (lf 11879702701)) (node (lf 132506252353737) (lf 138546787303502) (lf 132506252353737) (lf 132506252353737)) (node (lf 114852565098911132447113276) (lf 8560226080294565445652) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 44533509398541) (lf 1135014321366990912) (lf 44533509398541) (lf 44533509398541)) (node (lf 1007677) (lf 8265060173910305767468) (lf 1007677) (lf 1007677)) (node (lf 761883) (lf 6051207670890045292552) (lf 761883) (lf 761883)) (node (lf 3522861) (lf 8560226089090658467876) (lf 3522861) (lf 3522861))) (node (node (lf 12684861589) (lf 864776894657298448) (lf 12684861589) (lf 12684861589)) (node (lf 125907571875973) (lf 9298239972726016966702) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693637) (lf 7231790286609372577804) (lf 7315693637) (lf 7315693637)) (node (lf 3408215) (lf 8707836089169320017990) (lf 3408215) (lf 3408215))) (node (node (lf 3154485291) (lf 954875276826345488) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162629) (lf 1008922871206674486) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007368016167084) (lf 6051207674188580175886) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 109962102112272)))) (node (node (node (node (lf 1138821) (lf 138549404860432) (lf 1138821) (lf 1138821)) (node (lf 97318390292645) (lf 6420241642551826022428) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 954868679756595264) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312604388730732592) (lf 7969876223440722624526) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 13624254603) (lf 98966985949236) (lf 13624254603) (lf 13624254603)) (node (lf 31339638464533) (lf 8855392004271011168284) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 792714901499109396) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3482023) (lf 7305739397988488773654) (lf 3482023) (lf 3482023))) (node (node (lf 5704687637) (lf 954875284275494988) (lf 5704687637) (lf 5704687637)) (node (lf 4094009373) (lf 810743595673223214) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 7305703361494888349704) (lf 6241820701) (lf 6241820701)) (node (lf 3391803) (lf 8560118009296671146032) (lf 3391803) (lf 3391803))) (node (node (lf 29140078338053) (lf 1135001672419213328) (lf 29140078338053) (lf 29140078338053)) (node (lf 40136939708425) (lf 8855337974269622157364) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621357445551800420) (lf 9002749775282748817420) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3195235))) (node (node (node (lf 1409359877) (lf 918823944650850332) (lf 1409359877) (lf 1409359877)) (node (lf 34637770711055) (lf 783712102304301084) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322848423588720623630) (lf 8855355999663247949896) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 13724936101521842143284) (lf 7969669061156398088212) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 112710479093893) (lf 116561319460918) (lf 112710479093893) (lf 112710479093893)) (node (lf 6936804533563976614036) (lf 7084360466799689891884) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834291348) (lf 936849882931986459) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3522833) (lf 6494001601647080685604) (lf 3522833) (lf 3522833))) (node (node (lf 5838921751) (lf 116554004594755) (lf 5838921751) (lf 5838921751)) (node (lf 4228309039) (lf 864786791201767470) (lf 4228309039) (lf 4228309039)) (node (lf 6376054863) (lf 7674737322161552801800) (lf 6376054863) (lf 6376054863)) (node (lf 3293509) (lf 7674728341350577111096) (lf 3293509) (lf 3293509))) (node (node (lf 56628540203047) (lf 98961818288144) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333745161) (lf 1135006070466068532) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925323) (lf 7305739392490930634764) (lf 1925323) (lf 1925323)) (lf 3473779))) (node (node (node (lf 13221666949) (lf 1080949679992627228) (lf 13221666949) (lf 13221666949)) (node (lf 26941189365777) (lf 918820090991263772) (lf 26941189365777) (lf 26941189365777)) (node (lf 62128917192781) (lf 8855392030659290234956) (lf 62128917192781) (lf 62128917192781)) (node (lf 1777849) (lf 7305739396888977145876) (lf 1777849) (lf 1777849))) (node (node (lf 9961593105863866925062) (lf 954868685058244672) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 35737953558581) (lf 864785692227010604) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288981) (lf 5460875831733246869512) (lf 6510288981) (lf 6510288981)) (node (lf 3260709) (lf 7674674287159932289060) (lf 3260709) (lf 3260709))) (node (node (lf 1261056277933637640) (lf 1080987066810892384) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1728707) (lf 1008901980485697582) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 6493893502061884063756) (lf 1925349) (lf 1925349)) (node (lf 3359055) (lf 7674737355146901635140) (lf 3359055) (lf 3359055))) (node (node (lf 15637717129) (lf 954868679756480528) (lf 15637717129) (lf 15637717129)) (node (lf 8560262138234951729288) (lf 1008916274136809526) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 130307900154029) (lf 9002947933666353479692) (lf 130307900154029) (lf 130307900154029)) (lf 3277185))) (node (node (node (lf 11208351879) (lf 1135001675037114412) (lf 11208351879) (lf 11208351879)) (node (lf 12953460909) (lf 8265042150715703230492) (lf 12953460909) (lf 12953460909)) (node (lf 131956429430984) (lf 1080980466318360660) (lf 131956429430984) (lf 131956429430984)) (node (lf 139104060407996) (lf 6125057705276382412822) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 10035389090457605750796) (lf 109964249645128) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 417835) (lf 1008900880974069804) (lf 417835) (lf 417835)) (node (lf 778267) (lf 7231799291609604079624) (lf 778267) (lf 778267)) (node (lf 3457327) (lf 8707836070477622345764) (lf 3457327) (lf 3457327))) (node (node (lf 14832607389) (lf 954848888546885648) (lf 14832607389) (lf 14832607389)) (node (lf 8412634141899923931268) (lf 98961818304564) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 8559955859918876213260) (lf 6778560549) (lf 6778560549)) (node (lf 3539287) (lf 8707908156658962727000) (lf 3539287) (lf 3539287))) (node (node (lf 11745452171) (lf 1135019264605519888) (lf 11745452171) (lf 11745452171)) (node (lf 100344237589254090412032012) (lf 1080987063388209206) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298240007367613317292) (lf 7231862345302922264590) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 112155286855696)))) (node (node (node (node (lf 1138823) (lf 774704902311346204) (lf 1138823) (lf 1138823)) (node (lf 130304007577741) (lf 7379472334386467536924) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 1135012667535769664) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175145169) (lf 8560181040999756775438) (lf 16175145169) (lf 16175145169))) (node (node (lf 15944059559947) (lf 1008913530995081268) (lf 15944059559947) (lf 15944059559947)) (node (lf 93091568025198314593337380) (lf 1134992876326535196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 117112149942421) (lf 972858891627593748) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211529) (lf 7969876227838769135638) (lf 3211529) (lf 3211529))) (node (node (lf 99516339626117) (lf 1008918479804039244) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953559213) (lf 8855247898978539700270) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 8707655911099364409352) (lf 15101305045) (lf 15101305045)) (node (lf 3522875) (lf 7969876242132420296752) (lf 3522875) (lf 3522875))) (node (node (lf 10773348927598900822020) (lf 900815587817930768) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333745223) (lf 918833285802065972) (lf 57730333745223) (lf 57730333745223)) (node (lf 1621357445551784008) (lf 7969741114352389636108) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3211625))) (node (node (node (lf 2483134469) (lf 954852741669879836) (lf 2483134469) (lf 2483134469)) (node (lf 11142112670088899641358) (lf 9297942725255005323292) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 53331750412365) (lf 9298113886230101524552) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443547861) (lf 7305649324896429572116) (lf 16443547861) (lf 16443547861))) (node (node (lf 918820095354028164) (lf 123158389325878) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9002857884217955877012) (lf 7822230229749414133804) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12617996333166656897094) (lf 5239505895649074839560) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3473689) (lf 7674593222366639472676) (lf 3473689) (lf 3473689))) (node (node (lf 3825393685) (lf 1080980466318344259) (lf 3825393685) (lf 3825393685)) (node (lf 4362543153) (lf 8855301942174068244526) (lf 4362543153) (lf 4362543153)) (node (lf 12986944728738600517712) (lf 7969930263337716285448) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227975) (lf 7674737348549831868472) (lf 3227975) (lf 3227975))) (node (node (lf 11745419399) (lf 105557411676176) (lf 11745419399) (lf 11745419399)) (node (lf 110514274869385) (lf 900825483422728246) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930637) (lf 8707691942095406694412) (lf 68727060930637) (lf 68727060930637)) (lf 3449251))) (node (node (node (lf 4764803079) (lf 864785697394393132) (lf 4764803079) (lf 4764803079)) (node (lf 62125695688721) (lf 1080949679992520732) (lf 62125695688721) (lf 62125695688721)) (node (lf 53331750363153) (lf 1135019264605601868) (lf 53331750363153) (lf 53331750363153)) (node (lf 134155989614776) (lf 7305793440084505690132) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 9346855575561) (lf 1008911880586788928) (lf 9346855575561) (lf 9346855575561)) (node (lf 1405158271937331252) (lf 7527172396562072010796) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 15101272277) (lf 6051198663690790535176) (lf 15101272277) (lf 15101272277)) (node (lf 3211559) (lf 7674728330355460833316) (lf 3211559) (lf 3211559))) (node (node (lf 221195) (lf 1135030259721961539) (lf 221195) (lf 221195)) (node (lf 97926090784102505085681668) (lf 8265096203806836424750) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925283) (lf 7969633027961332547596) (lf 1925283) (lf 1925283)) (node (lf 3539279) (lf 7969930296323065118788) (lf 3539279) (lf 3539279))) (node (node (lf 15637880969) (lf 1135012667535654928) (lf 15637880969) (lf 15637880969)) (node (lf 5302231115) (lf 112155958018102) (lf 5302231115) (lf 5302231115)) (node (lf 139104396091597) (lf 8707908114877520871436) (lf 139104396091597) (lf 139104396091597)) (lf 94562496643088))) (node (node (node (lf 13356032135) (lf 1008901980485607470) (lf 13356032135) (lf 13356032135)) (node (lf 1080969475564880044) (lf 7822338307344378200092) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7718232147) (lf 1080987063388209238) (lf 7718232147) (lf 7718232147)) (node (lf 8389402689) (lf 7674584207470803320854) (lf 8389402689) (lf 8389402689))) (node (node (lf 1543675923) (lf 109962102227016) (lf 1543675923) (lf 1543675923)) (node (lf 1548467) (lf 8265096202707324796972) (lf 1548467) (lf 1548467)) (node (lf 104576584825608356753915930) (lf 8559964864919107715080) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3375413) (lf 7969786164642314584102) (lf 3375413) (lf 3375413))) (node (node (lf 1581213) (lf 1134992876326060048) (lf 1581213) (lf 1581213)) (node (lf 47834058006599) (lf 7379562419573154644020) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443613413) (lf 7674521151578461880332) (lf 16443613413) (lf 16443613413)) (lf 3473755)) (node (node (lf 24741897609229) (lf 131948912164880) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114897932) (lf 900825483825446976) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1925295) (lf 8560027918612425900046) (lf 1925295) (lf 1925295)) (lf 13086867472)))) (node (node (node (node (lf 1204363) (lf 89620667088924) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488486540) (lf 774704903586414620) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523139655) (lf 9298113881832055013440) (lf 44535523139655) (lf 44535523139655)) (node (lf 13651140117478999998514) (lf 8707836058382994440206) (lf 13651140117478999998514) (lf 13651140117478999998514))) (node (node (lf 24740957921293) (lf 1135006070465912884) (lf 24740957921293) (lf 24740957921293)) (node (lf 99517816152213) (lf 7084333445201925619756) (lf 99517816152213) (lf 99517816152213)) (node (lf 134705007206597) (lf 936838890701586468) (lf 134705007206597) (lf 134705007206597)) (node (lf 3244301) (lf 8560181045397803286550) (lf 3244301) (lf 3244301))) (node (node (lf 810733704834072708) (lf 116553870327875) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12685058205) (lf 918829986595913774) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 7674674271766769500168) (lf 14832804045) (lf 14832804045)) (node (lf 3440961) (lf 8707755012281399296048) (lf 3440961) (lf 3440961))) (node (node (lf 12148056197) (lf 1080959575597105168) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874309) (lf 1008905279020580916) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241481) (lf 7231916387398939181068) (lf 15638241481) (lf 15638241481)) (lf 3342697))) (node (node (node (lf 4630814725) (lf 85767678877724) (lf 4630814725) (lf 4630814725)) (node (lf 11879702695) (lf 7527082315773431414812) (lf 11879702695) (lf 11879702695)) (node (lf 62127843434569) (lf 8855446071655795523656) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104664330421) (lf 7305658332095684329492) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1171471) (lf 138549404860470) (lf 1171471) (lf 1171471)) (node (lf 30239992635415) (lf 900814488306368556) (lf 30239992635415) (lf 30239992635415)) (node (lf 12617996333166656798742) (lf 6124949611188743929864) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3391773) (lf 7305703376888051138596) (lf 3391773) (lf 3391773))) (node (node (lf 5973155863) (lf 123151745466435) (lf 5973155863) (lf 5973155863)) (node (lf 106115490054320) (lf 8265042160611307880494) (lf 106115490054320) (lf 106115490054320)) (node (lf 15101272273) (lf 8560262102494514708488) (lf 15101272273) (lf 15101272273)) (node (lf 3424585) (lf 7969930289725995352120) (lf 3424585) (lf 3424585))) (node (node (lf 12416589991) (lf 116553870131216) (lf 12416589991) (lf 12416589991)) (node (lf 114912455598217) (lf 105558888153142) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792233005) (lf 8560172032700990390284) (lf 68726792233005) (lf 68726792233005)) (lf 3391869))) (node (node (node (lf 2617434119) (lf 900814488306475052) (lf 2617434119) (lf 2617434119)) (node (lf 62126769446929) (lf 7822284264148849655836) (lf 62126769446929) (lf 62126769446929)) (node (lf 101553901350691461298454544) (lf 116554004594766) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2072701) (lf 7674737328758622568468) (lf 2072701) (lf 2072701))) (node (node (lf 44531361898505) (lf 1080969471201927232) (lf 44531361898505) (lf 44531361898505)) (node (lf 1581241) (lf 8855337969871575646252) (lf 1581241) (lf 1581241)) (node (lf 778333) (lf 7305577260705321746440) (lf 778333) (lf 778333)) (node (lf 3375405) (lf 7969885242734605287460) (lf 3375405) (lf 3375405))) (node (node (lf 10478164998020038606868) (lf 1135039060579942512) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 117111747322053) (lf 1080959575597432878) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 6051198665889813790732) (lf 7852597349) (lf 7852597349)) (node (lf 3391829) (lf 8707908145663846449220) (lf 3391829) (lf 3391829))) (node (node (lf 1044936279761125512) (lf 1008916274136809488) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1053954476615417994) (lf 5772001334) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127590573) (lf 7305577264003856629774) (lf 139104127590573) (lf 139104127590573)) (lf 4496736272))) (node (node (node (lf 9740205138888510980100) (lf 98960543236148) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7717969971) (lf 9298077833243826683932) (lf 7717969971) (lf 7717969971)) (node (lf 1744981) (lf 666609718919331852) (lf 1744981) (lf 1744981)) (node (lf 211113749512256) (lf 6789194535126662774806) (lf 211113749512256) (lf 211113749512256))) (node (node (lf 14161191059) (lf 1080973872671359048) (lf 14161191059) (lf 14161191059)) (node (lf 1548349) (lf 1135001672419557420) (lf 1548349) (lf 1548349)) (node (lf 14765670602) (lf 7969732104954111623176) (lf 14765670602) (lf 14765670602)) (node (lf 3359031) (lf 7969876236634862157862) (lf 3359031) (lf 3359031))) (node (node (lf 15033958556) (lf 864785690750451728) (lf 15033958556) (lf 15033958556)) (node (lf 13423403202) (lf 864790090273521716) (lf 13423403202) (lf 13423403202)) (node (lf 16443547813) (lf 6493992581253686394892) (lf 16443547813) (lf 16443547813)) (lf 3375457)) (node (node (lf 59927477755949) (lf 1080980466318344208) (lf 59927477755949) (lf 59927477755949)) (node (lf 112713566560397) (lf 8855337980866691924032) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722695761) (lf 7674638246268285353998) (lf 62129722695761) (lf 62129722695761)) (lf 5771911184))))) (node (node (node (node (node (lf 548871) (lf 131952334995472) (lf 548871) (lf 548871)) (node (lf 90673421184014633310388236) (lf 1080987063388209168) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 121510062301325) (lf 8265060184905422045248) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584161841) (lf 8560117990604973473806) (lf 7584161841) (lf 7584161841))) (node (node (lf 1006739467) (lf 918833285130903604) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579221) (lf 1134992876326469660) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 1062926485121359884) (lf 64327135043605) (lf 64327135043605)) (node (lf 3293443) (lf 8707655918795945803798) (lf 3293443) (lf 3293443))) (node (node (lf 1946329107) (lf 112155421147203) (lf 1946329107) (lf 1946329107)) (node (lf 4094074925) (lf 7084360467899201519662) (lf 4094074925) (lf 4094074925)) (node (lf 6510321693) (lf 7969741112153366380552) (lf 6510321693) (lf 6510321693)) (node (lf 3522871) (lf 8560262118987189125158) (lf 3522871) (lf 3522871))) (node (node (lf 1400995) (lf 94563771711504) (lf 1400995) (lf 1400995)) (node (lf 44535120453701) (lf 900818886755680308) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 7969732107153134878732) (lf 6912794663) (lf 6912794663)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 900809546141335580) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34637904994343) (lf 7084333436405832597532) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322848423588720623686) (lf 9298167925027583557696) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 13724936101522781798452) (lf 6789077440436839301140) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 95118293049483) (lf 112163272884278) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716973625493) (lf 8855220876281263800364) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406036) (lf 828759096714264624) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3440913) (lf 9002983967960930648086) (lf 3440913) (lf 3440913))) (node (node (lf 954862087519248516) (lf 131954482479182) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9298023808193998979228) (lf 1135002771930923054) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16980353181) (lf 7674728314962298044424) (lf 16980353181) (lf 16980353181)) (node (lf 3178821) (lf 8707908134668730171440) (lf 3178821) (lf 3178821))) (node (node (lf 8412526040113556504708) (lf 918833285130780688) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333810761) (lf 9298113875234985246772) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908937) (lf 8707655913298387664908) (lf 1908937) (lf 1908937)) (lf 3285391))) (node (node (node (lf 10000375941) (lf 1008913529384468508) (lf 10000375941) (lf 10000375941)) (node (lf 792729753094504590) (lf 9297969746852769595420) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 53331750395977) (lf 1080976068271784012) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007225) (lf 7969786154746709934100) (lf 2007225) (lf 2007225))) (node (node (lf 43433863536651) (lf 900827140743299136) (lf 43433863536651) (lf 43433863536651)) (node (lf 11437260579666835849238) (lf 1135001672419295276) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 5973401685) (lf 7969624018563054534664) (lf 5973401685) (lf 5973401685)) (node (lf 3178789) (lf 9002803831672416895012) (lf 3178789) (lf 3178789))) (node (node (lf 1261038683465875464) (lf 138549404860502) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1614019) (lf 8855355985369596788782) (lf 1614019) (lf 1614019)) (node (lf 843843) (lf 5460875833932270125068) (lf 843843) (lf 843843)) (node (lf 3457357) (lf 9002983986652628320312) (lf 3457357) (lf 3457357))) (node (node (lf 11879620745) (lf 900825483422728208) (lf 11879620745) (lf 11879620745)) (node (lf 8560262142083443769540) (lf 109956397858870) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132507057873069) (lf 7969930265536739541004) (lf 132507057873069) (lf 132507057873069)) (lf 3539325))) (node (node (node (lf 11208302727) (lf 1008900880973979692) (lf 11208302727) (lf 11208302727)) (node (lf 106114751783085) (lf 900805692616146972) (lf 106114751783085) (lf 106114751783085)) (node (lf 123159329734856) (lf 1080987063388209230) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104597410012) (lf 8560262109091584475156) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 44533509398537) (lf 918844280247222339) (lf 44533509398537) (lf 44533509398537)) (node (lf 516147) (lf 8855355984270085161004) (lf 516147) (lf 516147)) (node (lf 778323) (lf 6124994647185017716744) (lf 778323) (lf 778323)) (node (lf 3359023) (lf 8707800041680603316260) (lf 3359023) (lf 3359023))) (node (node (lf 14832345237) (lf 900805692213133328) (lf 14832345237) (lf 14832345237)) (node (lf 125908377247941) (lf 864790088797044788) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 7305577262904345001996) (lf 7315693605) (lf 7315693605)) (node (lf 3424599) (lf 9002983994349209714758) (lf 3424599) (lf 3424599))) (node (node (lf 11745468587) (lf 112155958018064) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 1135023662652096566) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855504637150434525356) (lf 6125057700878335901710) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 109955995164688)))) (node (node (node (node (lf 1204357) (lf 138546787147792) (lf 1204357) (lf 1204357)) (node (lf 97318390292621) (lf 6641602571436743295004) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 105558888267840) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177961) (lf 8560172033800502018062) (lf 16175177961) (lf 16175177961))) (node (node (lf 11476787339) (lf 98961818411060) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864357) (lf 9298113862040845713436) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726246480931749908) (lf 792714906532446228) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3514795) (lf 7674674279463350894614) (lf 3514795) (lf 3514795))) (node (node (lf 46732801187861) (lf 112155958018115) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107757) (lf 7822230230848925761582) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 7674638242969750470664) (lf 8389369933) (lf 8389369933)) (node (lf 3440955) (lf 8707691961886615994416) (lf 3440955) (lf 3440955))) (node (node (lf 55528894341157) (lf 810743593928343568) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852103) (lf 9298059832039456702516) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282160193960349040712) (lf 6494001588452941152268) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3309923))) (node (node (node (lf 2483101701) (lf 918820090991370268) (lf 2483101701) (lf 2483101701)) (node (lf 91276186993368266130636814) (lf 783712102841171996) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12322848423588720590862) (lf 1008916274136858696) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16980549861) (lf 8559964871516177481748) (lf 16980549861) (lf 16980549861))) (node (node (lf 112711552835717) (lf 5771911222) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424759972) (lf 7379508371979579588652) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587207) (lf 936849885817864248) (lf 48934106587207) (lf 48934106587207)) (node (lf 3375385) (lf 6789149506826970382372) (lf 3375385) (lf 3375385))) (node (node (lf 47832446984211) (lf 116561319477332) (lf 47832446984211) (lf 47832446984211)) (node (lf 1581121) (lf 7822284274044454305838) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 7969885227341442498568) (lf 1843297) (lf 1843297)) (node (lf 3342661) (lf 7969876246530466807864) (lf 3342661) (lf 3342661))) (node (node (lf 10847144912193109418018) (lf 1008905279020367888) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 99135164195684672269221896) (lf 8855446060660679245876) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925291) (lf 7674674273965792755724) (lf 1925291) (lf 1925291)) (lf 3195253))) (node (node (node (lf 13221798021) (lf 1080971123422527516) (lf 13221798021) (lf 13221798021)) (node (lf 62125695688749) (lf 954848888547098652) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750395921) (lf 9298113888429124780108) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443580633) (lf 7674674278363839266836) (lf 16443580633) (lf 16443580633))) (node (node (lf 11745222795) (lf 954868679756505152) (lf 11745222795) (lf 11745222795)) (node (lf 3825655861) (lf 8265006130714777223212) (lf 3825655861) (lf 3825655861)) (node (lf 5973385289) (lf 6493893499862860808200) (lf 5973385289) (lf 5973385289)) (node (lf 3309861) (lf 7969822192339821985828) (lf 3309861) (lf 3309861))) (node (node (lf 1261056277933621256) (lf 1080987063388209219) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1613893) (lf 1080959575597367342) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 7231763265011608305676) (lf 1876163) (lf 1876163)) (node (lf 3408207) (lf 7969885260326791331908) (lf 3408207) (lf 3408207))) (node (node (lf 12416589961) (lf 105558888153104) (lf 12416589961) (lf 12416589961)) (node (lf 8560262142083443769480) (lf 1080973869248479286) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139104396091621) (lf 8560262104693537964044) (lf 139104396091621) (lf 139104396091621)) (lf 89620666875920))) (node (node (node (lf 13355835527) (lf 95662008352814) (lf 13355835527) (lf 13355835527)) (node (lf 16174686381) (lf 8855337961075482624028) (lf 16174686381) (lf 16174686381)) (node (lf 1080987069898653896) (lf 1135023662652112980) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1139544861982818492) (lf 6493992586751244533782) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10035389090457605750792) (lf 954873083104755784) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 417819) (lf 1080958476085739564) (lf 417819) (lf 417819)) (node (lf 680011) (lf 7305586267904576503816) (lf 680011) (lf 680011)) (node (lf 3506479) (lf 8707908128071660404772) (lf 3506479) (lf 3506479))) (node (node (lf 990895282651824268) (lf 85767678558224) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8412670170696942895236) (lf 1008905279020384308) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 6051207673089068548108) (lf 15906709733) (lf 15906709733)) (node (lf 3359067) (lf 9003056061838852423768) (lf 3359067) (lf 3359067))) (node (node (lf 15772016811) (lf 116553870327824) (lf 15772016811) (lf 15772016811)) (node (lf 100344827885064449117683724) (lf 1135030259721961526) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1974507) (lf 7305649321597894688782) (lf 1974507) (lf 1974507)) (lf 112163272884240)))) (node (node (node (node (lf 1204359) (lf 783712101566103580) (lf 1204359) (lf 1204359)) (node (lf 6936768500368374268044) (lf 7527046286976412385308) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132620) (lf 954868679890862144) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16174948529) (lf 7969930266636251168782) (lf 16174948529) (lf 16174948529))) (node (node (lf 42333143932939) (lf 1080962877555081268) (lf 42333143932939) (lf 42333143932939)) (node (lf 93091568025198314593337364) (lf 8855446047466539712540) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771141) (lf 792723697592205339) (lf 134704738771141) (lf 134704738771141)) (node (lf 3293449) (lf 8560172038198548529174) (lf 3293449) (lf 3293449))) (node (node (lf 117108525670533) (lf 1080976068271767619) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953559197) (lf 9297969756748374245422) (lf 12953559197) (lf 12953559197)) (node (lf 15101305037) (lf 9002803816279254106120) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 8560172052492199690288) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414894044026257412) (lf 918829986595848208) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933166964745) (lf 8265060178308352278580) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175145189) (lf 8560036924712169029644) (lf 16175145189) (lf 16175145189)) (lf 3228009))) (node (node (node (lf 4630618117) (lf 954848888547205148) (lf 4630618117) (lf 4630618117)) (node (lf 97318524510351) (lf 810733698457960476) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843434573) (lf 1008916274136924232) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443547829) (lf 7674584206371291693076) (lf 16443547829) (lf 16443547829))) (node (node (lf 918828891447050372) (lf 131952334995510) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424645268) (lf 8264952087519248678956) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103366625961301253300994070) (lf 5460866824533992112136) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3490073) (lf 7969741127546529169444) (lf 3490073) (lf 3490073))) (node (node (lf 5972877333) (lf 1080980471888609364) (lf 5972877333) (lf 5972877333)) (node (lf 11806208975238779568176) (lf 9298023799943902789678) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 123709890961617) (lf 8560226073697495678984) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293511) (lf 7969885253729721565240) (lf 3293511) (lf 3293511))) (node (node (lf 95668720124038) (lf 109955995058192) (lf 95668720124038) (lf 95668720124038)) (node (lf 128107132035271) (lf 918839882200645686) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930605) (lf 9002839847275296391180) (lf 68727060930605) (lf 68727060930605)) (lf 3187075))) (node (node (node (lf 1543626759) (lf 864785690951942188) (lf 1543626759) (lf 1543626759)) (node (lf 35737416605713) (lf 1134992876326273052) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843385361) (lf 8855446073854818779212) (lf 62127843385361) (lf 62127843385361)) (node (lf 1024123) (lf 7674728321559367811092) (lf 1024123) (lf 1024123))) (node (node (lf 26939175854093) (lf 1008911876090257472) (lf 26939175854093) (lf 26939175854093)) (node (lf 12953526453) (lf 900814488709169196) (lf 12953526453) (lf 12953526453)) (node (lf 14564368585) (lf 6124985639985762959368) (lf 14564368585) (lf 14564368585)) (node (lf 3227943) (lf 7969876235535350530084) (lf 3227943) (lf 3227943))) (node (node (lf 1286173) (lf 1135030264486920288) (lf 1286173) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 8855392014166615818286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128658162860194) (lf 8559928838321111941132) (lf 128658162860194) (lf 128658162860194)) (node (lf 3178833) (lf 8560226106682844512324) (lf 3178833) (lf 3178833))) (node (node (lf 828759099600830600) (lf 918844280247222288) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7181295691) (lf 1008918473160097846) (lf 7181295691) (lf 7181295691)) (node (lf 139104396091565) (lf 9003056020057410568204) (lf 139104396091565) (lf 139104396091565)) (lf 98966985670672))) (node (node (node (lf 1122313) (lf 1008913530592428078) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 918820091662532636) (lf 1466419) (lf 1466419)) (node (lf 5839151123) (lf 1135030259721961558) (lf 5839151123) (lf 5839151123)) (node (lf 7584096321) (lf 7969732112650693017622) (lf 7584096321) (lf 7584096321))) (node (node (lf 5570207763) (lf 109956934729795) (lf 5570207763) (lf 5570207763)) (node (lf 1548459) (lf 8855392013067104190508) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 8707538817509052563464) (lf 1810643) (lf 1810643)) (node (lf 3391797) (lf 8707655927592038826022) (lf 3391797) (lf 3391797))) (node (node (lf 1843357) (lf 783720896249823248) (lf 1843357) (lf 1843357)) (node (lf 56630687948871) (lf 7527136372163099492404) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906676933) (lf 7969669056758351577100) (lf 15906676933) (lf 15906676933)) (lf 3490139)) (node (node (lf 59926403964941) (lf 138546787237904) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724082885) (lf 7822320312737077985344) (lf 114912724082885) (lf 114912724082885)) (node (lf 16108044462) (lf 8707601871202370748430) (lf 16108044462) (lf 16108044462)) (lf 116559171977232)))) (node (node (node (node (lf 1335435) (lf 85766403702812) (lf 1335435) (lf 1335435)) (node (lf 8707709974640019669132) (lf 8264916049926136627228) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232238784583) (lf 1008911876090413120) (lf 52232238784583) (lf 52232238784583)) (node (lf 2007157) (lf 9002983963562884136974) (lf 2007157) (lf 2007157))) (node (node (lf 42333143965709) (lf 105564055535670) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702322573477) (lf 7379481350381815316524) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510330671253) (lf 1044925280483049499) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162383) (lf 7969930271034297679894) (lf 3162383) (lf 3162383))) (node (node (lf 954848892909928580) (lf 5772001347) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16980091061) (lf 95662746550318) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 7969822176946659196936) (lf 16980353237) (lf 16980353237)) (node (lf 3473729) (lf 7969930285327948841008) (lf 3473729) (lf 3473729))) (node (node (lf 15369412773) (lf 1135002771930857488) (lf 15369412773) (lf 15369412773)) (node (lf 44535120437257) (lf 1080962874132250676) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908965) (lf 7305703363693911605260) (lf 1908965) (lf 1908965)) (lf 3506539))) (node (node (node (lf 9463472261) (lf 107212853395484) (lf 9463472261) (lf 9463472261)) (node (lf 11879702671) (lf 810733700068573212) (lf 11879702671) (lf 11879702671)) (node (lf 44535523123217) (lf 9298167929425630068808) (lf 44535523123217) (lf 44535523123217)) (node (lf 134705544077493) (lf 7969741118750436147220) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 25839664226315) (lf 138546787147830) (lf 25839664226315) (lf 25839664226315)) (node (lf 93694038668630720082395158) (lf 918828887084285996) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12617996332616565440534) (lf 6493884492663606050824) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3440925) (lf 7674638258362913259556) (lf 3440925) (lf 3440925))) (node (node (lf 3825377289) (lf 123158389325910) (lf 3825377289) (lf 3825377289)) (node (lf 565315) (lf 8855337970971087274030) (lf 565315) (lf 565315)) (node (lf 123709823844560) (lf 8707836055084459556872) (lf 123709823844560) (lf 123709823844560)) (node (lf 3457353) (lf 8560226100085774745656) (lf 3457353) (lf 3457353))) (node (node (lf 11879637129) (lf 5771804688) (lf 11879637129) (lf 11879637129)) (node (lf 119310502109321) (lf 1008911876090232886) (lf 119310502109321) (lf 119310502109321)) (node (lf 110016824881924623630630988) (lf 8707745985290935238668) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3416479))) (node (node (node (lf 4764917767) (lf 918828892922937388) (lf 4764917767) (lf 4764917767)) (node (lf 11216124835161333678124) (lf 864776896133988380) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 123709085556937) (lf 1080980466318344270) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389566573) (lf 7969885233938512265236) (lf 8389566573) (lf 8389566573))) (node (node (lf 44533509398543) (lf 1080971125838446656) (lf 44533509398543) (lf 44533509398543)) (node (lf 516157) (lf 9298059827641410191404) (lf 516157) (lf 516157)) (node (lf 761939) (lf 7674512142180183867400) (lf 761939) (lf 761939)) (node (lf 3391789) (lf 8560181053094384680996) (lf 3391789) (lf 3391789))) (node (node (lf 10478164998020038606860) (lf 774704900767711248) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 125907840344261) (lf 1135002771931185198) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 6124985642184786214924) (lf 7047258181) (lf 7047258181)) (node (lf 3424597) (lf 7969930297422576746566) (lf 3424597) (lf 3424597))) (node (node (lf 1044936280432230536) (lf 1080973869248479248) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1679437) (lf 123151745400886) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 7674512145478718750734) (lf 130307497500845) (lf 130307497500845)) (lf 13086670864))) (node (node (node (lf 13490004103) (lf 864790095440904244) (lf 13490004103) (lf 13490004103)) (node (lf 12148170899) (lf 954848888547295260) (lf 12148170899) (lf 12148170899)) (node (lf 46734814781461) (lf 675616918174089228) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162371) (lf 7231916392896497319958) (lf 3162371) (lf 3162371))) (node (node (lf 12013723795) (lf 1080973869248479299) (lf 12013723795) (lf 12013723795)) (node (lf 4362575925) (lf 8855446056262632734764) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 8560027915313891016712) (lf 1810525) (lf 1810525)) (node (lf 3408183) (lf 7674737338654227218470) (lf 3408183) (lf 3408183))) (node (node (lf 303139) (lf 900814488306286608) (lf 303139) (lf 303139)) (node (lf 109964519030918) (lf 8265006135112823734324) (lf 109964519030918) (lf 109964519030918)) (node (lf 15369543845) (lf 6789140486433576091660) (lf 15369543845) (lf 15369543845)) (lf 3408225)) (node (node (lf 59926672416781) (lf 1135023662652096528) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871693) (lf 9298059838636526469184) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722695729) (lf 7969786151448175050766) (lf 62129722695729) (lf 62129722695729)) (lf 13086933008))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 131948912074768) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651596) (lf 1135030259721961488) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323533) (lf 8855355995265201438784) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454063665) (lf 8707691943194918322190) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 80396297311661228071944203) (lf 98966985883700) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 29140480991253) (lf 954848888681562140) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632900) (lf 738668406630473742) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3350935) (lf 9002803823975835500566) (lf 3350935) (lf 3350935))) (node (node (lf 3557007381) (lf 954875282128011340) (lf 3557007381) (lf 3557007381)) (node (lf 4094074909) (lf 7379508373079091216430) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 6789194527430081380360) (lf 6241820749) (lf 6241820749)) (node (lf 3277113) (lf 7674674293757002055728) (lf 3277113) (lf 3277113))) (node (node (lf 1466531) (lf 1008900880973791248) (lf 1466531) (lf 1466531)) (node (lf 48933166964805) (lf 7822320306140008218676) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 8560027917512914272268) (lf 1908841) (lf 1908841)) (lf 3539297))) (node (node (node (lf 1089541) (lf 900805692213452828) (lf 1089541) (lf 1089541)) (node (lf 26941189316623) (lf 7379481341585722294300) (lf 26941189316623) (lf 26941189316623)) (node (lf 100948774286038799349235726) (lf 9298239982621621616704) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13724936101522781667380) (lf 7231799298206673846292) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 112710479093899) (lf 5235040310) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702591025301) (lf 9297942734051098345516) (lf 134702591025301) (lf 134702591025301)) (node (lf 9002984002601856041108) (lf 1062946276330831899) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3457297) (lf 8707908120375079010326) (lf 3457297) (lf 3457297))) (node (node (lf 1237015) (lf 138546787237955) (lf 1237015) (lf 1237015)) (node (lf 4362592311) (lf 7379562416274619760686) (lf 4362592311) (lf 4362592311)) (node (lf 6510338135) (lf 7969876220142187741192) (lf 6510338135) (lf 6510338135)) (node (lf 3195205) (lf 9003074054247129382960) (lf 3195205) (lf 3195205))) (node (node (lf 1368103) (lf 98961281417232) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 1008905279020646452) (lf 48933703852041) (lf 48933703852041)) (node (lf 13355992207901063725098) (lf 9002803818478277361676) (lf 13355992207901063725098) (lf 13355992207901063725098)) (lf 3457393))) (node (node (node (lf 13221601413) (lf 1080949679992365084) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 864776894657511452) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 1135019264605536332) (lf 62127843418185) (lf 62127843418185)) (node (lf 1908953) (lf 8707655917696434176020) (lf 1908953) (lf 1908953))) (node (node (lf 9961448974183116652550) (lf 918839882200670272) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11437260579116744491030) (lf 7379562415175108132908) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510288983) (lf 8559919828922833928200) (lf 6510288983) (lf 6510288983)) (node (lf 3195173) (lf 7231952429390097743908) (lf 3195173) (lf 3195173))) (node (node (lf 1261056275651919880) (lf 138546787303491) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1630403) (lf 9298077843139431333934) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 5534662810227242549260) (lf 942187) (lf 942187)) (node (lf 3490125) (lf 8707908139066776682552) (lf 3490125) (lf 3490125))) (node (node (lf 15637815461) (lf 918839882200645648) (lf 15637815461) (lf 15637815461)) (node (lf 7969930299079227113608) (lf 954873077803057206) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 139104127639757) (lf 8560226075896518934540) (lf 139104127639757) (lf 139104127639757)) (lf 3383707))) (node (node (node (lf 13355786375) (lf 1008913530458210348) (lf 13355786375) (lf 13355786375)) (node (lf 12953460911) (lf 7822320292945868685340) (lf 12953460911) (lf 12953460911)) (node (lf 131955422757064) (lf 1135030259721961550) (lf 131955422757064) (lf 131955422757064)) (node (lf 139104597409980) (lf 9002983966861419020308) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 10035244958226898321416) (lf 918844288233209928) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 516139) (lf 9298077842039919706156) (lf 516139) (lf 516139)) (node (lf 778315) (lf 6493929528659879837704) (lf 778315) (lf 778315)) (node (lf 3408175) (lf 9002947946860493013028) (lf 3408175) (lf 3408175))) (node (node (lf 12684861581) (lf 918820090991050768) (lf 12684861581) (lf 12684861581)) (node (lf 8412670172896167502018) (lf 900818886352879668) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564549) (lf 7674512144379207122956) (lf 7852564549) (lf 7852564549)) (node (lf 3473751) (lf 8707908146763358076998) (lf 3473751) (lf 3473751))) (node (node (lf 11611234443) (lf 1008918473160097808) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 131948912230454) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368015970476) (lf 6493992582353198022670) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 109964249595920)))) (node (node (node (node (lf 1335429) (lf 138551552344080) (lf 1335429) (lf 1335429)) (node (lf 103915728511141) (lf 774704901438930972) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132676) (lf 1008911876090347584) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177937) (lf 7674737325460087685134) (lf 16175177937) (lf 16175177937))) (node (node (lf 13624270987) (lf 1008905283517022260) (lf 13624270987) (lf 13624270987)) (node (lf 64324987297813) (lf 1008892084881113116) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530437) (lf 828743703551475732) (lf 119311307530437) (lf 119311307530437)) (node (lf 3547567) (lf 7305793441184017317910) (lf 3547567) (lf 3547567))) (node (node (lf 99516339626131) (lf 112163272966220) (lf 99516339626131) (lf 99516339626131)) (node (lf 8389107741) (lf 810743596210094126) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 7969786148149640167432) (lf 6241755165) (lf 6241755165)) (node (lf 3473723) (lf 9002839867066505691184) (lf 3473723) (lf 3473723))) (node (node (lf 10773348927599370608674) (lf 95661135872016) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 57729796874311) (lf 918833285265195060) (lf 57729796874311) (lf 57729796874311)) (node (lf 1621353597059760200) (lf 7231871351402665394188) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3342691))) (node (node (node (lf 4630585349) (lf 85767142006812) (lf 4630585349) (lf 4630585349)) (node (lf 11142049619144025096206) (lf 8264925057125391384604) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 12322848423038629232654) (lf 1135017065582280776) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16980549845) (lf 8707538824106122330132) (lf 16980549845) (lf 16980549845))) (node (node (lf 112711552966797) (lf 123156241842230) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857885867424759956) (lf 7527082324569524437036) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232775720983) (lf 972886379418288198) (lf 52232775720983) (lf 52232775720983)) (node (lf 3408153) (lf 7231871364596804927524) (lf 3408153) (lf 3408153))) (node (node (lf 10134634630) (lf 1008922871206674499) (lf 10134634630) (lf 10134634630)) (node (lf 4362592305) (lf 864786791738638382) (lf 4362592305) (lf 4362592305)) (node (lf 6510321745) (lf 8560181037701221892104) (lf 6510321745) (lf 6510321745)) (node (lf 3162439) (lf 8560172056890246201400) (lf 3162439) (lf 3162439))) (node (node (lf 10847144907794593103878) (lf 1080962874132037648) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455614661) (lf 9298167918430513791028) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 7969822179145682452492) (lf 1941613) (lf 1941613)) (lf 3277173))) (node (node (node (lf 1105927) (lf 1134996726765027356) (lf 1105927) (lf 1105927)) (node (lf 35737416622097) (lf 85767678771228) (lf 35737416622097) (lf 35737416622097)) (node (lf 62127843418129) (lf 1008918473160179788) (lf 62127843418129) (lf 62127843418129)) (node (lf 16443449529) (lf 7969822183543728963604) (lf 16443449529) (lf 16443449529))) (node (node (lf 11745222791) (lf 105564055715904) (lf 11745222791) (lf 11745222791)) (node (lf 4362543159) (lf 8855301941074556616748) (lf 4362543159) (lf 4362543159)) (node (lf 6510288969) (lf 7674485120582419595272) (lf 6510288969) (lf 6510288969)) (node (lf 3326245) (lf 8560118002699601379364) (lf 3326245) (lf 3326245))) (node (node (lf 237595) (lf 1080987068958376032) (lf 237595) (lf 237595)) (node (lf 46734412161093) (lf 1135002771931119662) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 7305550241306580729868) (lf 1876131) (lf 1876131)) (node (lf 3457359) (lf 8560181070686570725444) (lf 3457359) (lf 3457359))) (node (node (lf 15637881009) (lf 1008911876090232848) (lf 15637881009) (lf 15637881009)) (node (lf 8560262142083443753096) (lf 1135017065582231606) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132507057823949) (lf 8707836057283482812428) (lf 132507057823949) (lf 132507057823949)) (lf 85766403489808))) (node (node (node (lf 11208417415) (lf 900815587818102830) (lf 11208417415) (lf 11208417415)) (node (lf 132504104607917) (lf 9298059818845317169180) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728595) (lf 9298167936022699835476) (lf 1728595) (lf 1728595)) (node (lf 8389533793) (lf 6789140491931134230550) (lf 8389533793) (lf 8389533793))) (node (node (lf 10035389090457605734408) (lf 954873077803057219) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1007667) (lf 1135001672419491884) (lf 1007667) (lf 1007667)) (node (lf 679963) (lf 7674521149379438624776) (lf 679963) (lf 679963)) (node (lf 3522863) (lf 9003056033251550101540) (lf 3522863) (lf 3522863))) (node (node (lf 1237135) (lf 1008892084880637968) (lf 1237135) (lf 1237135)) (node (lf 8412670172895966150788) (lf 1080962874132054068) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 6124994649384040972300) (lf 16443580645) (lf 16443580645)) (lf 3391835)) (node (node (lf 8633859947400709554314) (lf 5772001296) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114947084) (lf 1135039055815114806) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175161519) (lf 7674584203072756809742) (lf 16175161519) (lf 16175161519)) (lf 10939383824)))) (node (node (node (node (lf 1335431) (lf 810737553593761820) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488486564) (lf 774704903049543708) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854107422429315212) (lf 8265096213702441074752) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057660081) (lf 8560226076996030562318) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 24740152582149) (lf 1080962874132160564) (lf 24740152582149) (lf 24740152582149)) (node (lf 101716973740197) (lf 9298167905236374257692) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307415701) (lf 792723702625468452) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326217) (lf 7674737329858134196246) (lf 3326217) (lf 3326217))) (node (node (lf 117110136348821) (lf 1080976073842098252) (lf 117110136348821) (lf 117110136348821)) (node (lf 16980123837) (lf 864786790262161454) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 7231952413996934955016) (lf 16980386013) (lf 16980386013)) (node (lf 3375425) (lf 7969885249331675054128) (lf 3375425) (lf 3375425))) (node (node (lf 12148121765) (lf 95663283355664) (lf 12148121765) (lf 12148121765)) (node (lf 57729259986953) (lf 8855355988668131672116) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388489) (lf 8707610877302113878028) (lf 132506789388489) (lf 132506789388489)) (lf 3260777))) (node (node (node (lf 2483200005) (lf 954870333855924252) (lf 2483200005) (lf 2483200005)) (node (lf 11879702699) (lf 7084360458003596869660) (lf 11879702699) (lf 11879702699)) (node (lf 44535523155985) (lf 1080973869248593992) (lf 44535523155985) (lf 44535523155985)) (node (lf 16443416757) (lf 7969732111551181389844) (lf 16443416757) (lf 16443416757))) (node (node (lf 918828892453707914) (lf 131948912074806) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 31339772796967) (lf 8855247897879028072492) (lf 31339772796967) (lf 31339772796967)) (node (lf 12617996333166656897046) (lf 5534653800828964536328) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3522841) (lf 8560036937906308562980) (lf 3522841) (lf 3522841))) (node (node (lf 3825393673) (lf 1135023662652096579) (lf 3825393673) (lf 3825393673)) (node (lf 12953559225) (lf 7822320302841473335342) (lf 12953559225) (lf 12953559225)) (node (lf 15101305049) (lf 8707800026287440527368) (lf 15101305049) (lf 15101305049)) (node (lf 3342663) (lf 8560181064089500958776) (lf 3342663) (lf 3342663))) (node (node (lf 12416508069) (lf 112155286749200) (lf 12416508069) (lf 12416508069)) (node (lf 119310502125705) (lf 105558351282230) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129722466349) (lf 7305793435686459179020) (lf 62129722466349) (lf 62129722466349)) (lf 3219847))) (node (node (node (lf 2617368583) (lf 900814488306286627) (lf 2617368583) (lf 2617368583)) (node (lf 62126769446957) (lf 7379562406379015110684) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192721) (lf 9298167931624653324364) (lf 62128917192721) (lf 62128917192721)) (node (lf 1007731) (lf 7969876226739257507860) (lf 1007731) (lf 1007731))) (node (node (lf 44531361898509) (lf 1008913531800387648) (lf 44531361898509) (lf 44531361898509)) (node (lf 12953526453) (lf 7822320301741961707564) (lf 12953526453) (lf 12953526453)) (node (lf 15101272265) (lf 6493920521460625080328) (lf 15101272265) (lf 15101272265)) (node (lf 3309863) (lf 8560172045895129923620) (lf 3309863) (lf 3309863))) (node (node (lf 10478020865789331144716) (lf 1135039058432458864) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 97926681115941660810297348) (lf 9298113871936450363438) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 8707502790911056789516) (lf 1876069) (lf 1876069)) (node (lf 3211601) (lf 8560262135479863541828) (lf 3211601) (lf 3211601))) (node (node (lf 1044936280432230564) (lf 109956397858832) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 15772262603) (lf 1080976068271767606) (lf 15772262603) (lf 15772262603)) (node (lf 132507057627309) (lf 6051198666989325418510) (lf 132507057627309) (lf 132507057627309)) (lf 98960543219728))) (node (node (node (lf 1140924421) (lf 1135002771931029550) (lf 1140924421) (lf 1140924421)) (node (lf 3691421747) (lf 8265060165114212745244) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 1135039055815114838) (lf 14295916691) (lf 14295916691)) (node (lf 211114554949728) (lf 8560027923010472411158) (lf 211114554949728) (lf 211114554949728))) (node (node (lf 10134659219) (lf 109964249710664) (lf 10134659219) (lf 10134659219)) (node (lf 1466539) (lf 1008900880974135340) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 9002686722688942260232) (lf 1810635) (lf 1810635)) (node (lf 3424565) (lf 8707691956389057855526) (lf 3424565) (lf 3424565))) (node (node (lf 1843393) (lf 810742494416699408) (lf 1843393) (lf 1843393)) (node (lf 98531217785703672605851654) (lf 864790089736650804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676901) (lf 8559964867118130970636) (lf 15906676901) (lf 15906676901)) (lf 3539291)) (node (node (lf 26941055082509) (lf 116554004594704) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323595) (lf 900825484362317888) (lf 130306155323595) (lf 130306155323595)) (node (lf 1974385) (lf 9002749776382260445198) (lf 1974385) (lf 1974385)) (lf 116553870237712)))) (node (node (node (node (lf 1597579) (lf 107212853133340) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488437388) (lf 8855211860285916020764) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523106831) (lf 1080969471202082880) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727329415221) (lf 6051207677487115059220) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 42334217707533) (lf 105557613084726) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702322573461) (lf 783720898397323308) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470204565) (lf 1044925281758674980) (lf 134704470204565) (lf 134704470204565)) (node (lf 3244303) (lf 8560226081394077073430) (lf 3244303) (lf 3244303))) (node (node (lf 954862087519248530) (lf 123151745400899) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12684992669) (lf 95663283421230) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 8560117987306438590472) (lf 14832803997) (lf 14832803997)) (node (lf 3506497) (lf 8707800048277673082928) (lf 3506497) (lf 3506497))) (node (node (lf 99517413499013) (lf 98959670804496) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745221) (lf 1135006070466002996) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175145161) (lf 7674638245168773726220) (lf 16175145161) (lf 16175145161)) (lf 3539307))) (node (node (node (lf 10000343173) (lf 1008892084880695324) (lf 10000343173) (lf 10000343173)) (node (lf 11745452199) (lf 810733700605444124) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192783) (lf 9298239987019668127816) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135041811574325428) (lf 6789194534027151147028) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 43431850270731) (lf 138551552344118) (lf 43431850270731) (lf 43431850270731)) (node (lf 11437260579666835947558) (lf 94563771793452) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 1777753) (lf 7231754255613330292744) (lf 1777753) (lf 1777753)) (node (lf 3473693) (lf 7969786163542802956324) (lf 3473693) (lf 3473693))) (node (node (lf 5972860937) (lf 131952334995542) (lf 5972860937) (lf 5972860937)) (node (lf 581699) (lf 9298059828740921819182) (lf 581699) (lf 581699)) (node (lf 843877) (lf 9002983960264349253640) (lf 843877) (lf 843877)) (node (lf 3539273) (lf 8707800052675719594040) (lf 3539273) (lf 3539273))) (node (node (lf 12416508041) (lf 123151745204240) (lf 12416508041) (lf 12416508041)) (node (lf 128106595131529) (lf 1080969471201902646) (lf 128106595131529) (lf 128106595131529)) (node (lf 110016824868412175078228012) (lf 7969885229540465754124) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3441021))) (node (node (node (lf 4765048839) (lf 954857689941966892) (lf 4765048839) (lf 4765048839)) (node (lf 11216124826914795126800) (lf 8855301932278463594524) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132505178579145) (lf 123151745466446) (lf 132505178579145) (lf 132505178579145)) (node (lf 8389566557) (lf 8560181044298291658772) (lf 8389566557) (lf 8389566557))) (node (node (lf 26939175837705) (lf 1135012670153392192) (lf 26939175837705) (lf 26939175837705)) (node (lf 499763) (lf 7822338316140471222316) (lf 499763) (lf 499763)) (node (lf 761931) (lf 7969660047360073564168) (lf 761931) (lf 761931)) (node (lf 3457325) (lf 8707755005684329529380) (lf 3457325) (lf 3457325))) (node (node (lf 85837127663780156267462668) (lf 810733698323546128) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125908377215173) (lf 8855446057362144362542) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258149) (lf 6493920523659648335884) (lf 7047258149) (lf 7047258149)) (node (lf 3539285) (lf 8560226107782356140102) (lf 3539285) (lf 3539285))) (node (node (lf 1044936280432214152) (lf 1135017065582231568) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 44535388921925) (lf 131948912164918) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127393965) (lf 7969660050658608447502) (lf 139104127393965) (lf 139104127393965)) (lf 105564055535632))) (node (node (node (lf 13490004101) (lf 900818892459933748) (lf 13490004101) (lf 13490004101)) (node (lf 98968060313746) (lf 85767678967836) (lf 98968060313746) (lf 98968060313746)) (node (lf 64327403610181) (lf 828739305504964620) (lf 64327403610181) (lf 64327403610181)) (node (lf 3187075) (lf 7674638250666331865110) (lf 3187075) (lf 3187075))) (node (node (lf 14161207443) (lf 1080973874818842696) (lf 14161207443) (lf 14161207443)) (node (lf 4362575917) (lf 9298167914032467279916) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 8707601867903835865096) (lf 6510321749) (lf 6510321749)) (node (lf 3424567) (lf 7969885243834116915238) (lf 3424567) (lf 3424567))) (node (node (lf 319523) (lf 918828887084204048) (lf 319523) (lf 319523)) (node (lf 109964519030918) (lf 8855301945472603127860) (lf 109964519030918) (lf 109964519030918)) (node (lf 9003074085041038983332) (lf 7231862344203410636812) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3440993)) (node (node (lf 59926403915789) (lf 123151745466384) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301381) (lf 918839882334961728) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194641) (lf 8560081961807954444302) (lf 7584194641) (lf 7584194641)) (lf 123156241842192))))))
set_option maxRecDepth 524288 in
private def p25573 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13ec07f8478893b1274812469582fe074c2c086970d2a1c543bc879b0dae412c2c881af1dca17dc83750a7867a0d5a852c17f036112660bf85830931428e3258ee383a6161c0ed82111d7a428c77140299b0600a4069807aa14708ec848c06f1f7108460e98cf92122091c2c3821103b14286289853c8423084409c909f9ce642760378fd4a13712c41bc5091a1223b823b8c4f30ecb1d943d98770a133160c82e509780da0e0284ac6050b21424e30281d2a123074c12385870c96077a039c0730701423e07d84faa0371a5c80d858c8f1f1b642a487150f1d3e461a38f9086f70e0c1bd47a18f6e1e82846c7b50d39031e04280c6a11703548398d82a0cb3b4c7ffc04301011c263e3870905e13b8e7398ecb026e33e2151c2a31ffe3b4a0e9cee303a619248325089846e0be282ec17f20b9421e057811ca10705846c150659d9641940318e730c8e420a832cecb20ca33e2306c56d0b5218342f2505b85724182820c5a5010112ae82081ae83a7416c67c8ee303a6169484344a7894e13d425550879d96191c77081411c6a421601f8080a10704ec7705081868a0db283fc54b0be941ce01e808089330ae40d8440d868a011c20642a3892e12648398ed2846b08d417c429985460a6417c504da09a1cd283ec01b001a02c2206c40d06d541ee11080d0a0f3058402280b2a0ef0c5c33350758306090c0da50738ace3b9a838c60d20d11e2e3db878b0a9141be1109068a0db16a42f2506b867a00bc1ab50698b5217d2832c64720c90fee1fd84faa0cf07b417c506582863b82831c02f2085416e771864720b541860bf8585036141061139040a0bf0ccc130505d844e06ba82dc6491dc2050c765505982c2011405c50559d6605fc77e837d039a3af411385fd206e06ba1becefd1d6639cc76582b920aa0df282bc5f90b1541562fc9037a06e1b62108c13f1c690836108820d05f1414e0958378a0a305840bd504f9f661cc2153c2a7024141363bc86d6a0931cd48248588a09715642c750498ef21e62823c58f200e41167f98790a0870cf42b3847f06ad41060b78deea07f17cc2aa503d80e63f0a81dc5790aa940e62408356892b15e424a8ffe8f130d143c450378e2a1e6c2c54029805a00a46c150358ef21a521bfc06706fd40ce02a8085000d0df60bf837ca06305fc11381af018e1b5434fc7b10d3d0df62c1805b03610ad61a3837a833701b41be411983360464158c2b505e60ac2817c30305fa0bfc55c45eb81ee046a2f3c5eb0a96179a816c7c10dbf1ea436f46e38e461b8a815c5810b1d40a60f18230a04f15f40d25025892613ea811c0890161408635583ed0e461d2280fc44308ae113c621501d813e29da80dc7150f3540662ba8fa49dfb16042c18efca02f045c1575015811202d2809c3450a2614541b7471385e21c8c38946ff8f661bfa0f3c217043e079c0595011811202ca3d6c7930f6e1eb2807c299023540360c281e70049402e00b8554a0131614803c33f06ed401619f805f06f11ebe3d287ae8d8f012c08e469380f61b1c3db8692a0071ec437850018e421e423acc7790eb11efe3df875d8f661d727ffc345077a010c1b64ffd82fa00cc2af81949ff731cc500844118c13fe600386c50f6a19f27fbc33d06a93fd6019803b1ac53fce3da872e832305f40c84ff180c602027f7c33d0aba0e6c1aa469b8d361b227f6c1e505f13fae2ae839f0b1d18ee31d8668817303dc08e40b7816e002c05c4fe98a360d6c2084fe78c7215521f9c3170a2e19ac2d4812487db0fb426f83f28cdb1474317866c9fcb148433541258cd219ac2b98554823f047c00681249fc7012c1b44683800e1a0c3404fe18b560f6a7efc07107013f763bf86b18f661ac27edc57106cd3f662af81908937124424d84fa9faf012c0904fd581ee04ba7e9c57508120dba7e8cfcb0f253f3e2be804d06d53f360b982729f971edc3634fc9876a3f0a367c0f905f11a1e34386ce9f8f027404f8a1e9f8b0e041e54fc3868e0df27e0c31106753efe0aa817a8e971d2c3e3877a9f7b045408880249f77146c2514381868e0e027dcc18303693ede28a845d08211a6e3d8869a9f6b1f1c3a547a38f621e8a3e4c7b10f913ece3db87269f631dec3b0c7c70ec11d3e354877c8d171a2c3a746dd8f7a1b72348c6910e9610b27d7cfad09791da63c287688d131a243b24fad8ed21e14381472b84ce0cea366c72b0ef21b327d5c521082d001637b87b30d79000600280010aba0d542c78fa98e4e1edc3c94fa784b609444c94fa58b52178a7d1c1e50bba3e860cc82168f873ddc3e147a78d161e9a7cfc2df05813e760c2818705f13e6e0f2821a9f0f3e1c4ee825515b53df61938f7c8d771c64354c7bd0d751a3634686a89f330c640f28263032e3e5c20382169f2f065c18c82148deb1ef437a4f9586920d2c27d4f9388e212da7c8c07106f93e3e2da82069f1b0c0c1808a6e9f17079418c82f89f13053c288815a9f0f095c12d897c9ef7136c7bd4f858d221d8425b4f838632065c10e4f8186520c9c58c4f7f84620bac1604f7d84ee0b023c4c57906d91c863da86d08d1f1a3c39046ef8d1e1bba33fc67f0f121522375c7a90dd51b963e386e48f771ef43dd4f7b89be10aa7bcc319042d3dde34686c09eeb053c04d815d1ee703ac7b8c6bb0f7a1a8a7b7c3d7081d) (q (ReplayFast.packedGroup 6 0x429a64cc7b302e11f2e301853e8f8f160c2c28edc8f7b181c3c6d007208a14fa2c9c2b90f1903ce2c0841f00b200d407987848b231e4429fc5930a7e164224fc49f0f111ede34286d68f6b3fdc29f90068f67018c3d8cff10f57003409747a98d3e03223d2c79b0aba00e43c98fb3214d1e7e2c090068f3b015c84c47598eb21e623cdc55d0b191e36340904d0d811e161f28fee8f073b6c0a08e328e6f1b642c282270e6e42ac0d747799d76181c76e46979f2a1a5a3bbc05720611dd61858f748957011425547738b0642523b7c30d1f1d1db61a2903a8ecb017c82d475b82fa3f620adc14f02b5198e32a8662831f05f40c7419582fa06520c9c17d032505760a7815c82bf053c0af4157829e055a0acc14f02b10d4619e835086a70cf41a94359867a0d623a8c2cb1ef90de619f8378835f05fc0d741ad82fe06b2391c2631f451c1639187048d871c8c36146b78e461ada355c7230d551c2e3c2870a8e8f1e143c147458f0a1d423a1c7850e8d1ad63c286b48d0b1de434247358ef21cd2043c7a9010d1cf63d487448e771ea439e46a78f521a9a397c7b30e751bde3d986f68e0f1ef4383467d8f7a19f2393c7bd0e851c363e3870c8df71f1c37d47158f4a1f2a003c7b5000d186e3d5861a8b4f1e7c2d347118f3a169a2a4c78d0a9113ce3bb84f28e1f1dcc279470d8eda13ca385c77509e51c1e3b784f285e31c4417846f18e1a0bc234cc70f05e119f638582f0810f1a6404340078cfa001a342c685000d1b662c2805f0da3107c80346c180be41820cdc34703351a760c090268d03017c8044479806e3fd2206c3491fc10f6e1a28fe286ff0d147e9436f868a3f6a0f7c18503dd0dae1a483da834b06040d24369868a0da21b3c34506dd09fe0c3827e86af0d2c23c42a7868a0daa10fc34506cd074e1a28fce8363160c03440c780b2017c6f2402983623b6406380591bde05bc01441b19fbe00a2034c39f00d102262c1817f0eb606c2014c0291ce6022403281d31d9604cc71a908503a63b2c739813b1dc200a41db840d00ba3b6210cc21905ea087a0e9c029037e02267398eb30d020dfc77081351c6a074c014805b018e019c0e68ebd06fe3b842c1817f011237bc11381af0db21c543cd8fc30052074c1d98feb1da502260638029007e019c0e9858302fe073475e808107060ecc769855d212616343c987910f6e1ed439386d1035e08840688029007e074c2ae833d003602246c1803506ae410c23d82a71dcd0dfe014805b06fd1a067398eb300b610347708e7302763b2a255c1610236006c058440d80520dfe06383b706fb0d1c1bf42a38b521782079d04f200d031e01480f31dc2031c1518e350282073476542a3854639cc07b802906db018c09740c783a63b640798ee10726160475e836d018e074c75e82a31ce63b640bf858109550db63da879121290a8e0e98ed901e63b841c980c702760b4c765855b0c8a3b9a079c0290546073475e836d01e638d21bdc575081903ce1bd83830052074c76c83891da6010c7f88e7301e6031c0e980291db20dec1c48ed300860e0c85681a702fe160419f808100c237bc1139055035e3b943698575081a1edc6c18681006240ca1b6c0c703a63af40148ed906f60e247698043068a0e0c856817f0b02161c24b836d0a9615d477285fd0b161e443da86d1035e088430c85f486f700a4151906f06f639cc85680c702fe074c76c858120561e443da84aa86f742b406381d31db20b4e0bf8581067e40ac3c887b50da21cbc82981b08547031c0d38ed90052074c76582a307060e24769804305a638d4099876485a700a40218345215a074c24b836d0aea3b94854837c8547074c0638ecb215a12fc76c85810052326c64c9083205638d40998e7308fa018c0978ed3001a0ef404040c783a63b640148eb300ca031c1c1838920c906d636082f10f0a1c42063ceb3018e06d40df8028836b38d476581b51dc204ec84f4261866619ea0dac029214638d41518ecb005201940c181d31db2160419f902b0f261e443ca87970f6e1ed43d887a50e4e1cbc378870706f2424c1998fd51ce604ac169828104c208840da42618546098401440c780523acc0df802900ca3b640e98ecb026605047398ee1215a424411081bd06f640ac75e8ed302de1e441de8def0f6a41cc845869d018e360a856c02903a6156c2ae8ee7092a3b4a855c7150db142a601f8ff0a1070a8c01481d30b02163c3c887b50da21264739835580c63f52130c25d04c242141de84d51da6047c8418035013e0d52851c1bd1d790a8e01481d30aae1574151506f839a3af281cc0610101403e00580d0a00340042c644ab8da212aa771c5a90aa933e61a285f3207501a601c8feb1f5201a23b2cff11ce50dde01c833f0da61b643db87150e4e1cdc1bb447d80720cfc3c987910f6e1ed4393872f06ef0d541ab837906ee120c23e852b07a613cc3b284b68eb740042c7437b8072074c2ae8581067e163c3c987b70e4e0d5c24286431dcd00a667c81d300520e8c7698345072e0dec76c46958efa08463de875a80d30cf42ae9038805341bc77182111d7a33e48518e3501ee3f540098009009e01c403780691db23acc6f7869500520584807820d0161428e8518ee1027e33e2837d06f1ce5426e35d8334a0df428c770813919f1409619f909a8d2f) (ReplayFast.packedGroup 6 0x15f424f45fb8ec612ca2c9c04706d10f8e2af83e28b2315f402683668117022c206402d8b020e5c016855f093113de0f782f8895b16b40f7449f809a420224cd01b00f51256025849e8907141c238845987de1cf438743b18ae20ec220dc28d083510762b58ff6883715a40c94419876a066a1d8c3b1054d104e296817a87f7403c04043e3806607dc0c843779f961e4c2c643538e5a1a1c0c943518902429a178c04101010b4e2b581910d9a429a130cfcb0325097e11e80d0825b104c27b84188107161402f817f067e1c847f981c10d820de4041812d000d07062c2805f0e4241ec0d740558b021e4c3c88fb31fe63fbc21b900680070154032800303820e046f641c18006015464c8383005207040df81bd1be6379c2c086070a7e1e447f9825f1be201741308de280bb0174812426185a637c212fcc9900060154014825f038237cc1de8deb070606fc6f481bd1bce181c29f87950f921e4c7d983511bc60174178844104c10d460718d490c0e0e0c1a8844d04c10d462ae83511fde11ec01c90591bad097e0018055193200a412f8de3070607040df81bd00fe37cc6f48de70276181c6f8853f077a1e4c6f58fb30f0a352426a81331bae058408f811d04fa006c05883190c860ab212fc00300aa019464c8383005207040df81bd00fe37cc6f386070a7e1e4c3ca8fb320060b4c6f883bd1bd61e146a484d520b2375c01c8fef07ba3ee4110825f025e07c400d80b485a737a484e83e2800701540e08002819312c4737400380aa06fc014835319320e0c1bb82d3077a0fec20d80290706107c02c8ed71d8203741f28d871d9e327c64e84bf13de135c26a89f113da13fc293847100060f7c27987070d861d8c25b81331c7205640b089688007107c02c8459083a1d54001908d01910f9601a83e50839116e36f8698883b11643ab87551f663fcc3da441b80520d4c64c838306ee0b4c1de83fb0c123b021fdc059083e0bc62c090071fe61e4417886070a7d0bc61788eb885a70d4c1bb80590052107c64c838305a603741fd8ec085a70b4c7678ee900aa04ec73b8141213a38e2169c37719320d4c169802906ee107c64c838308b50b4e02c8029083e0e0c16943b782c20ac21bbc055037e0d4c02a806519320e0c01483811dba1de429f8795200601941c08ebb01ba3b247dc822120bd07b60f6855486a706f402a42d39d7e0b4c77442f18b02157482342d38b021ef2112cfa90b1103ce29684571ff503c60338380818f145429e40898a2e1992043c05b0931015664c85a5193200a40448055070637cc75b8ec1010e360c76e408780ae1cda02ac089193200a404383831b0601546f28de71bda016c2c186070a7e1e447f9837705a5015602a80f31d563ac4303841f06a5021e0448c990052075c03e83831b060edc6448c871bc637946f38ded02fe160c303833f018e14fc3c987910f2a3ecc3908ff30f921b040d7868106f2088c112841b083a3f540978dd701e20bc46f883bd1bd61e1401c87a50d06120c23880870e1d0bc61bc833f190e322425686451bee156c29886770cba198432f870b05e21c4413d878a876f03cc7558eb10c0e107c02c83538b021e32079c0f30e663aea079c79d0c0e1c842c8408999320e0c01481cd01e602246f98eb71d9e0edc1a98edc876f107c2c94353839a0edc774813b1d9d022607981cd19320e0c1a98de51bd2016c2c1849905721b5c39a808906ef0e0c2ad855d1bee37ac24a83b31be240946f6435381e6326403e802906a60ddc2c083811d610dde0e68ead06ee3abc2ae80550706163c3c88ff31b061b447584377877a04ec75a4353839a0e0c2c1837706a63b1c6c18ec90f061b621a9c05507060d4a1bbc1cd07060ecc1bb87331d910dde02a83538eb21262079cc9900fa01fc1c1802901e632246438de31bca37cc2c183531bda031c2fd8d490e620f146f584bf0aba04bc00d80fd01ee375c1bb847d035e14fc110879a8bf7160c1c187311bd61e143928fb30e421e4c0d7853f044217dc2fd90691be91cc60e68de900fa0ef46f8812f01ee0f8e0a08dd686a7160c03e83b7076637c46f580691faa375a079cc99070600a40798e771cd6360c73886d91fe61e441c187ca81e7326403e807f070600a40798fdf07c60f143d48edd1d6e3b5c36c87311f6604bc07b8e3900720d4c24286431ddd1ea601487a91d623abc20f80590b02401c3c1cff30f221e0a3d4c7c7025e00a400d80fd01ee1ccc7688e330aba00e42c787931f6608347fb83dd01691e6e2fb820d1f9a02c23c1c6030f350f8e07983e319310fee2c083fb200d0f8e03e812f00fe006c07e80ff07c51cce36c83fb9fe61cca1f1c20d016202d40b483fa86a70d4c85383dd07c6155c77682130c2241b23acc7210e671e443e540f3839a326403e8383005237bc71a8d7d0e661e0c3ac8eb101e63aba3acc17f0f521d6419e8ed08f0736046bc8d7f0db215747f9879120551d6604280570f523b4401a87588e670e0c71a807d077a39cc0a087331faa356a399c0d7010a1e0c758841f00b2160439990068f071ea47ea87829afb3b2475687a91af939ce76d8eb50f52361271acedd1d6e361c3d4c057010a035c20f86d90e671ea43994def9932360e03e83808eb31e14392800701e204ba22dc6030a62116c3ac853e8f0b00d43c24c9b8ace))) (q (ReplayFast.packedGroup 6 0xa741ab821d09f6102c20280f0a19f0d74078506f879641bc1e650cd85ee0bd415650cb819a0092864d0bd1fdd166e82990950b35414643188670aa9166e2f990510b36178c2b985770ada194c15884bf0206431e3388afd18e62fac85e812b064e3fbc860c1490d6a1c7a2cdd0c10be642cc2cd90c58c6a067481950c3859e2b0285ec2cf17d5252e4a5894f0aa942ce85990bd0aa943062f990510bce42f423490b30ce2319462a8afd0b76027c21b85551b9218d405b819d076d42fe2da8ae2a17b19c44a550bb88d203c48558366a17309f40125051a0a242e42ee90bb02f542e62f990b8a177079418c8523015e3e2c10e829b02d942e685990b4a16f17cc7ca90b4a0a3098c82850b586323e742aa50518be6079418c90b50bc215cc0d082b120a2085285ac1e50632085c0c081a10aaa42ce338894ea09b146c1ad904d094137ae6f586b88e87092c0f1830d0a1a16ec04f900f0dc21d0c82a8c0ea163148c0b650af8636148c7ce90ad9f2a1552855c0f10012010c1c083cca1471a3438f41ed9f3a07b417c509f849e0954551509997ba030c590508d8652423284ac2d920a5424e2d18618a11b0c9c590508b803e034231ec35f0c7a15fa813d0270565420e1e980c3086e14ac215507b803604ba078c3cf01e20f1283ac35b081d41be1ae8468a0cb096c12a8afc852f0a5c17c5063822e05b282fc2970439414e8298baea0b3027c82ac4371bc5414e5be830320a6417a807c5bb201d414e5be90550be22c445be905320c60cd438b86e50df62e9c5b6812b05820bac82c506396fa0b3c5b65061813e03aa82fcb7d0ce22eb282ec6530b361552818c4d52061416e18f80af043541668278b9aa0a70ca48295055849e414e2f88b10a09f030c118504d89f2103a823c319022e02bc0b6504589aa045c818503b8a223aaa819c35d0afd40c61ad84a6a05706742aa502785ee0872812c29b0439406e095814aa01f027c103500b8e861b82804c23120031b9438b47538d561d4a7edc5ef0aa9181e22a860680ab0e1402a43e5870a0f92162c389058908961d5822486a715a41a94ee18b063b821efc4df07bd3ae61858eb89d63149c7ed469b849e1a6a3dfc3090f7d27b62908eb08f830c1c3e04659863227b2169c03b05a50d4601c83508caf015c82e461b8cae186a2d3c6590b4d3f661858ed09fa70c747ec4e6b861e3f4a20ec03b08391c4602f87109bcf0c346f34df3862e37ca34ec5251cd50136026869c9da3143c7684ffb8a1e426c7684ff78a120424187815a9feb1454230853c9fdf0bfc12a83349f9b143c7e64fe38c6e12927cfcf9f06693f8612c87749fb713047c944f387a6141c2794fd98c62199a179c2f705e6065c10b47b586321ed27eac31905b2065c3dac7b513d93f4e288815c9f9f113c075406b80d63ee22efc5df1fc93f3604e815c88130aac087900c87f3094412789dc845b0bac1938335056e08b2172c3f9081213ea162c5810aba40ac01787930f223ecc7f990a7098a3b9a161c2c505ca0b0a33fc6570cb219fa112c55d044a418a7d6c0091f851b361ad83ce835f40040d746878ad61a1a1a9c6cd051e0d4a7d1c03b0ad60642772c01920150ee61dc8ee49f1f042c084895e9efb10040e94f758c2208ec8344eef807e0472396c97701422692343c03b083a1cb434381908d2715ac01d869303213b862ac858c87c30f8438649758aea010c1dd8ee08f7f042c3df42a993aa2594050897c849b0aa434d897b049a274234dc24904a22622154c9751336095c4c840a38d36028a024c04905513bb62ba8eec805b014c0164eed880239c2773c05306f13b962ba8ee188020a9a76dc62f0cd13b664be8a13013a2b4a2fec61308cd126602985fd0ab20e5c2c084989da7168c1e4463b8a3a0c7431d4ed1814205722e1c5c30b9e155275cc4330a0202840ae87371d713b2e37f871a9d8f16ac27d4ec1830a060c1224ebd8a0a1f02154c2a91c653ae62808de29d6f17342e085549d671a2c3b34eb18ba6105a757c5051d553ab63558786841302ac0b6420584120b841024eab8616026c0ae4e7788d604b2739cf551a6a0e2c7af4e718c1e41b2737c51f0c5e39aa3dfc5090c42198c3df8e389cd70c8c3344e3988e213142454e35811613ea398c50d0e62379a6f2c5251bc937de17f82491bed38ce2bd81a487bf13b41ef84889bef078c1034df588e21c326f9c5170cd537be18b866a8ddf08c4377842a9bdb1c2436d82029bd71b941184de983c609341034de78b7614343314de5864619aa6f1c3d307dd0f461e8834d081d360e31886688a931a142a445c58ba217142aa4d7d8b5215cc2f04c9f8a2e0c8433585c902491f1e19087c6993b1a2c2154c9b9f5a0b02644c321190f145c33447c78a2e1f1a4f7c6c30ebd27b60cb82ac8f970f4c21547c78baa19aa3e0c10702b51ef615987b585ee085a3d4c5af07d11e6e04882188f1b02440af478583a636f23c1c12b06e612ea3bcc12b05811d6639b83ea8eaf1cdc0af46ef8dde1d4a3aac6af02891cde39e86be8e670dac27d47318f821cf41f746af8d521aba368c0490da11c960838d688e2316140d7470b81f209fa36cc06b20e91b4607d811a8d3308c437586988c0f110c22786068d9b121464d468388561986345870e8cbf1c2436d82068c0f3fdc8278680893f) (q (ReplayFast.packedGroup 6 0x456613a870922970cac5de51278a563ed43b091038856417627684b6a05b167c3294ea382f618c47514f7b813a359a751c311014a452c7ce91531ef62a5c4228a1d152a16d46a586350c6e190c7718a89151e2944262812b1c3605bc7514f7b814a452c8a9914d205a026c82e8c79224e440c7da8c6708863dec7f0515788aa03ba82ed14b22a640b404d81e3014a453481d86b90d7e1b9436f876f20ba08c41958beaa2ab01d40a3502d814a2bfc575863715e62bdc7fb8ac1098a11c429586b902563e126f3c30d1bce40b4807515384e23f028a8c0c315d5452e188861d014a452c8a7c2710675440e350910301d54536129824b15f9452e5b08a2f15462d7c8728511061e16d468ac6c31a29039e04d80e6a2932bfc04d8a96a28f053c0da514596c228bc55190e5013644fe35f86df04090296052913f0a4a0c648a285c91f3a04928a2c0a51bca44fa8a1c4372283030c075513fa26a05ea10bc1e504c6085a89ecf7101dd1abe357814ca26f142c89b513b8d3a05ea89cc50b060244de084815aa26b0c641358f82a177042471c50b58022008c08e4c6f813a05621dbc30f1f9909961878f88833f040c0a240a584ca31bc052819f226a234c46b8f8b03660edc0bd419f85b202940f29135048a31bc13288d311ae0c6406780cd216a42ec0d09095042e08540228573033d44d613180a4a24b0e246954265814a099418c8f8385aa0cea052c2d901490ede17b827d076d34563e286628813345432e8d12814b421c2048f83032e07548928c6f11a6235c0bd80a51bf701840318170814b065c18c80a488133e0c18c833a814b02947cb82f70811352e0618a80999b33346a580e11bf534366668cbd01ae34320cfc31905620abc0cf90b8a24b065c18c803f007a44927c1c2d91f05411e28f9046a2670d5c27d512d8206439a073ce6b1ee2039a3aac30f0eaa3e22894c6fb0d713e0e8438c6f04d609b446988d7032e05ec89481db0c82167415881611f0544a618c8197225244640b85129832e0184052907f1f05029605480a4a23b01e45fc5119a23a0db23dac1a10f69029618c8161014a42e415543b79f2e02941db51179b42343c0698dfca16f0e0c2c7507983be44a40eb4c6f85b20cb48969079216e2d84194819718f2096c5f6911f210e31d4095913318de44640a54c6f8992445c63751338d5a1ac437d871b1f3d42f616f833498df12fc2628c6f0ca542de0cb832d225a41e463c825b02f60c640f28263042a02bc62b844f223611a4783507982f642f40f2826305b23e5c05780a520f205a487390b6a17b44b48998671217944ce8468281053a44b42cd8303066a1c74353867116be30ec03c912318c944c625f814ca25f13340a6512d8be244ae0cb826d05b2168487081df225301947dc4f93898a3e4a893c0c318cd44967cb82f70555418e28f9062a247030c890c43d01d9447e85e82cf0ce22fb288ec27d01ee0aaa88dc2cf17d9446603a807903b6445e2d28c3c85670bdc1595115a136055a889c2e106694446077818900ea077a637c63718dd437e86f8200a16b17cc85a510f8c621a72886c5b718ad442e048809f02da148c62b506d856215dc83650c78c6a431a884cc7518ce030c221852b01d61a843518fb50d5210ac26f815c9f0715540f485a91f05441e2eb8218a20b17b42aa51038886319a880c43718c9313e2278c4e824b3e5409250ffa1363f3287ec09d1ee543e62e98fe4a0032bfc87c90011fdd43ee1808fcca1f32d8457f8c6721ef078c82750f58b4a194a879c6a70e3a0cd2878c187217143be0f482f8a1470cd485180eca1db16d40f18202a16302bc85850eb987610f463250e98ce22d7a873c1a10c6a0ac2871d0e306e613b425e50e5954640ec51743bd877a2b02871c43d06e6109a870c5a104da065c0eb50cb84ea1c22862c0c3181d42ee13e8f8aa12b033c8655053853a414c84a90bb0be24312104c113041143165668b310e86301446988d70b4617b42aa85c3218942ee2f885a304da42ea86fc18905554376061832b1bd7078c1258deaa1b71b7c35f50c9817605c21ded03b14a10ede0548024853b05ec8299095053a43241db83bca11701f401244f796b21de459043bd863617b41de801b04fa13da1ded0870b3e0c6c7ce908b0c6a194c0ce83bd03ad1d163a2871e877b18440ed83bd0afd431e0ce82b0876f0c647ce817b0bda0edc86386350aaa008c84543b786323e7417b827d211618d40d083b721ad422e2f68ee5211643660978170a1af0c642e881a10439422e2f685551dca422a71ac169015e38d286ac0d102e137ae6f5903aa1a7043c0898024a1a31cf482a412d86b604b280bc31b202d43262f8829ca0b314342dd9058a18f0c6415682af0342059485650bb832e075c0ef807d1f71166e127825b16bd0a7682990950b360a72843c6d91f7201bc0b8505d81863192787c045210d0a7614e854d0a9e152c31a905d097e42ec13990650ce2431c85e81031e1e0ac432e85771e1942ee0d082b1020642ea860c2cf17a942ee84683030ce22d7c6398beb217a04ac12790c106690a7614e840b8ce242348328afd16be078c63280c304621bac38e90c8853b169414e865309aa0c642fa81e90b5605ec17c827d06ae13ec0b28405832e0ac214ec6370c8642cc18c85a903d216ac17c90bb04fa) (ReplayFast.packedGroup 6 0x2eb42f98555173616d412c84430b3a4444686460d84ce0b6c2f885f30c1a21145288841151e2a0454a8555059a16d412c84430b3a1efc7868f0715123bd42358c6589aa194a306cfcf059a026c5f585b504b231943064fcf812e3fe45f582771f9d3fe604d85b504b21834686828f1b313f3e04d8097020e30b46cc859d04b2252a7ddd0851ac931961468c64985b40ec35e86f70d620c340838c2d052a062430e81df0ca601d48984fa587fa13ea119c1070ea908be11982e7045d04b622f812c9f13043c27c8fe89b3336642558e3e9e7f19c45f54ef186ca15fa73bce770ea13bbe319903e9d973c342fc8f0a9d4714443e04e779d960cd2700c6330ca537e6183850b021a056a6f3c03f0235345607e827e985b0c24616903a9a1b026c89f903a98cb026c81d865d227d30b608389518d7a1bdc14847ab802a046a395c1e3061a40ec1958655228d1b6e5d78a4116da2c4455a90dd17351aee00282948c57006c00a90d48c4f18cc2aa460d8a220c3c68a8e6a8a83007400780b288db18ac2a08626814b0a7c3d580b4812f0294887809685ab0bfc103409782f60b5404b42bd8012047204bc097014a0c7439542bba03e440462a429f8026002405a429d803e004405841ed83da319422a8c2c83db110c0f641eb8d861daa0d4c6bb1fdd05862dd8c54814b02940b0817b0636025c16c823b047a08dc2f9817105f209f41b6812f1f123b920d1c327066905860528267012d044e8328acd04b2308a052c2d90149043e1ad8fba814b3f046868097014a3bbc0b08aff17da30941939065059e3fbc38b871d0df61a9c087827505ee319c306824502e2069c09382bc821f3f040b08c2517da0c9c0528aff059e3fbc38d86b10e321b7477790651946329417f895512a2343418d809705f207840f5867d1d46366488581030226043c84a80251bf2034c683814500ca0aec77841619dde3f046868097014a0a040b081a90346419414e846b223e19c48758f0683db10f461d41a384fa0bdc0c388d70be615540d1909502e20914037c06f025d06a604b80a5035217cc31a90b283530a7c5668c230b6a09640d48e471e1a05043218f22835315cc7d241619dde3f04686831b012e02941409067035241940f69017055e0ab4089810f02ca05840c08d9f053a3e5424f8b43212a39dc2368ccc83db029483280970636187436d82f903c2379c3d381ec83530c6c56688d711a6308c2da82591e7e0abc1568113021e05840d490951b4a380406b80d305f23c7c68981eb211611aa79fc8d703db18d40f64ef58ae6178a306c0a515fe025c05d860d04fa061c1ee82090f4e42520d1c11303460ac2777c5f1012d367e2bb85e29a1b3f040bd4c43863a360a256cc43143a0274571408d811a12b2666cd0d199a034c06d8d9e9bdb14942058de4994f14847f285c70249310e04d901c9697049c864460d8c1a315a5a1cdfb01010826291831b0411025e16c809695d71ac40a44ad9813e3f3a3d3cf950a46244a15bc637202d025e04b831b056e197e2928de51f3a102e2d48124856f0adc20587a7014a106c56c440b814a0adc32f840a8db719c457e465f8f4e0adc052841b012e0c6c14085ed0db6421c56c829d0cbe148c8578599033a076c6fd820901012b66846911b2001197e14e8ad903c60ca42328b430462030c84c8aeb18860b3c308865f1e0d2d0e17f86e70dd61b7438e900f21823fba575c4650186426462182cf0b76197c79f4ad996962d0c59d9059086e027c03c87490d5603ba36dc0a508360a0457f8aa315d60c0c14e832915b201e489186a70e3a430c19a465f886e112461642b9a04203ba15bc0a50f4e106c04b8b311dde09cc36d8273159a0c6c2919069184a308c2da830d1662078c32a8ca71e1a421c77a8bbd06560ae415b8e851bda197c0c4809103aa0d540b646db959a309461185b5061a078c32a831b0bce3014653809f1bce403c6d2861d0db605848ac82ae9ddf1e9c61280a5159a2cc40f1841b0502414c8628bf9223a303c89186a10dca452c1184ea3863602440b090de8837427c20d8b308f4f05cc04b460d886e4182163c11720560ac2102c09f0b76081204bc17b014a025c18e8ea30c76199c3348521058e41b430685a90bca0674156827d210e3bbc0ed441b849e092c56642c7812e0c7475186670c220cea0e3d0db040d025e0bd81c7152e02947519153012d06a62bb8fa4812f287454a85b5062219541868a2f03c6092c4228843107e21043d38275151e2944195812b1a9608c437386e90dba1eec33e86ff0ede43b4271815102a60b1c16080970cc606a47fc841a9f1306742ce81da8c170b3c19a41c7838e05ea2a4c1ab035215220e3c60b22a60c4475181c70616026c7c48c79014a45348844f8983c6026c18580a5229a053c32a903b0d721afc36f82010ede06245f582ad0656432a0e3c0a50c16454c8a68ea315fe2bf418780a515820c4419d908715ee04ac0e382b102063e2435e86b115e6051c03a807903b6169456c4af3897e132487a8ad8838f029457b81c70ca62bac25f80c30886449c35086b901da44dc03c8af309aa2b623d3c2ad05f206742d685548c172d8405290e50d7a1ac435f87a715463a8c8a98b5f04b216d48a28b5903120ac40818b21210e04ac305865303b612fc8aa460b8b0e169430584551675)))) (q (q (ReplayFast.packedGroup 6 0x3e9481947bf83ae367c7654687802641ea277c955129e19c446b408b81162faa275c1270a92163c045820d0caa13dc338832b11ae2df41a98277061215fc16086fd0e0619f43b484eb09de12dc26284c9182e0d7c5fc420d975e2d84612832905fa39da0f6c67116fa305c60285b30f7d022e6118c79060640aa000c00104c6025c0a8831f03da05c4045820d0bea41a430fc5ad04390836131820b1bd20be2045c0af011608322c7cc73183a19c463a420d82d2083427d847d820209fa0f6c00104c6054418f80971a2a176a000d01f04e608f40b88fdf024e17cc04b824702a2345484482fb02d6058c7ca83530b3a00040e181cd0c961914837846b03da00a42c7847d1e7d163e69a8cdd1a5634cc69c828f07262e2223ec079223a40845c444799986371409f8d6686a715547728003804204ba000c247203e025c139823d02e2049c68a908905f639440a88167064617cc11d859d00060db400680008007076c6cf80030363187c88f8b7c8007410400185f91a42034c70340039a3e034c70240018b3a155c123901f012e09cc11e8171024e345484482fb02a2058c0b3816b06463f7c2f9823b038a37ec040836d003603fc27d836b06ba0f741c18e510a9206c400180f1097e190c343835308f2180c77e8cad19563ccc7268f2b0b1e000423e44799e7a035c702435388f236d46b083531b5106c61ee838307820fdc0d84e51a0562faa0d8c549205606c4343c61f059e2df20d8d0410d0e17e477b8f431ca206c479846879d9e3d1c79781ff0d0d41066d985f91b6140ae6118bad20430c9c73b501f82e6054201ec03d202130ee61e8c3b0ce22fe2145c00b0515176e87785f4877b176c3168666850b053c1de828502bd407618f90b0a02f027489e8fcc9513041c544500184ee1aea7fcc31716bd1e3e17e829482c305848868afe835b05fc3c781ac9fcb343c68883931a150a7e14f90729f9f11240774e39821638e27bbc1e3060a19f279fc07917953c3618486629deb15dc83c4c2d859a0a52101c6dd0cfa0a24101416182c216cc85f416182c22bf22cdc59b185a2cc2778c19904313b6e1eb85f49cef0b2c73b4d4b8a36105c6a584149da306640eb4e338c663bc22a4c54917d937be10a85a90aee178235dc3070d7637e2047c08f06d504967ce81250cd537a613f8d9980360054068415182a205ea6a5c35b08d5172616682c0824b1724092415182a23436189826b0959254611886ef0dce13ac33e46f986e601e469646f3860e053c37986f90e123ddc27087c08de3041c183814f12a20a4427086f0800b00143e04951860e041c4a887c0994f06642ee82189947011408d4ca181b20cd2647d04103a9323600d800d0165322e16682908d9b169426a86cc98ff093c87f4a8982162a222efc3210bbd31ee0c0818303ad30b62cd825318452d7e28e8eda96430f4c21b842a8d77043435d472b867e1caa579c5b721a21afa0fac1f50e112bae2aa87b78a421eda56cc45f212506360eb818d03b905460a8817a82a7143c82a415182a6054418b884095470c5c54acf9d194d210613384ac907f0c5c33447b78bb21de631686648dc318bc332445b9916323433e428b801203420a9c15302f50a16145828508b608021dec3050779054e0a88317050e054a256c2db0675054e0a98a1d012e2ad41838151062e3e746538ae31f9a1afc3538aa3095a2bf48a6883e82a705440a9866d862e0a1e16d914e82a7054418b8f9d194e12b404b828705b6054a143ca41175a2c441438b95061608ae6f490db1da1054e0a883171f3a329c2568097060a054c51787791641054e1828151062e0cec1238f9d194e12b40f18153152a29dc3db82070dc21a346a58ad882a7078c18283170676091c7ce8ca7016e12b404b814f020e055c35f86df210e081c2d78def0cda13f408f8c7b1aba0aec0a9822b0ee920fe227915101d51bc637b86f08f6f16bc2db8fe514ed1de613b8317059a041c0ab86bd0dee0a5430e86690a421de2143c5af0b6e3f945ca4153862e1ae435f87090dbe054c10382010b5e0a1c7f28def0ef302dc28e811f1ac11cae02f87b70e211b6e57586bc8c3f0b341688bbc82a305440bd460d847a09ca2d3c3271fdd152679f8bbc89ef43a459844ab85f20236120808c82a3054454b914917da025c16d84f718f212ac2f88b6089ef025c5d78aff04b213dc5b08267059a041c6cc44f7812e12ae1958aff03c62ebc13b8307029e0b3408381570d721c2463f84ab191d0ef635c86bf0e121b7c0a942838da212820c6c0411c65062e03c912282a70bac141820082a318340a88ac115460cac04b8ab504ee287475182cd0d721bec3bc8af682a3183404b86db0c1a0b6c0a8830d164229441de824b03c6026c35f86df0ede08045f581890b4209c483c4151861a183416d865504ee13dc517883f1086092c0f1832b059a1cac54a85b5210e2a3c09582c10dfa1c1436e87bb0cfa43b427884e302a2054c650818b031a169c331861f0a911cae1958271194619f4373904f150113de13b860d05b6026c81d86b90d7e1bec36f872b059a21045af82590ede0b9c27b48418b4209c4616460d85b618345608097156a09dc50e83071d460b3408386bd0d621bdc14a861d15ee04ac57981488c1b0b6c3068097148240ec35f86a70136223c44982670be2) (q (ReplayFast.packedGroup 6 0x7ec2d885bb0b723f640ee89df0d721af4164866b1be6199437d86f7063a271430e89a3049204e43a8829304f206b2112c3971991012623080b70c26118c02482b51b8214ec1d58dbe809306dc03a8461016e184c307861508c610c42fb82250fc61f9c4be89d713aa25941e987850b76277c28b866b1be6199417a831d138a268c124899303b217bc12280491fce066c6b2810d13b11e1628783ef092b1d243618fd8844b03641128dc30336355a112c0d900ea08940cd8fc300e214ec6a381391a0d08966c88dc100a215640d7824b049e05dc56341b788c202dc309860f0c2a118c81e9005044a36746e1853b1b7e0eac0db81431b5506de0db80d90db2353a0dbc97d036e07e46c0422588c6118430a860f0c2602dc2fb90050b020e5c1128da50ab216343c88ff31976017409f8d71213a357a112c46308c218543078613016e17dc80283970b02014c19f80750862089406c84950f0a15642c687911fe61e7c773885704aa07e41258da90a76341c6a482c503a635326d4c463048605dc593478580ea3724162878503bd125606c84950db2355a24ac0d9072e1604029833f0ab216343c88ff30f3e3b9c42b81b70929215e295858d0f22215c5698a130cfe0f4c2878b21029e1d3435487270e0e31bc1f584710f4912560fc86d91a9108961cb85f7005a25f44eb89d507a608940db8d89093216ec017802b13be35fc6ad8517092a1992112c39713aa01d40ef81d3044a27146d98499005e0ccc6d44db3866636ca112c3970b0217dc6f989df0b7605ac6e482251b79401681e8dd31b82332480281b71b6214ec0a18dcca00b368c6c381f912fa036436c8d5499930e5465fc53b1b9932ee29d8da08507118405b86130c1e18542318cc90a7614e46638cc5200a077465d81d90b06074c65f8069196a0a9408f80490505401681e8cc10b020e4c82587911fe6017465b8ffb8be242427f2cfe5141216ec4f44fe58b6e16d44f5429b85361c2a0d7c583035d3e9608486db226d360e18e85171b05065601b85690329176e18c8f8b0bb53dde29c84fa9ecb1dc425e4f438b0a401279fcf631e6319747b24f1f82561d42680c65d1a01111678f89dd088a27a278fc453089a30aa228c45108ae275215ec01505793c2e69e865d1a7d3c1e0ac874f0a6537266e7853b1b913bf618c8197204d31e618c82f720bd2bae0b085c715d5308e28284ff12d631e461189711ff219d44b14c238a0a31e427f896b1846174c0b04ef7860e056a702ce0507460e5c7884ded864637b2637c50f18dd3b9616c90e09d9f18dc82243bd86420ef275ec3071d793b061858ffa8f6b15bc3da4ebf9a4e0e6c69d4e7f8616057273ec57906cd037666680d901aa03746614cb381ca038c6594e79802600240584e51808e0a9a6cfcd9f1e39381e88b8d079a0e334406f8d52845708ac6cf80e519a1345e68b83891a31381678a838b1e3136d631a81a10afd367e1158e149a431c8c398cd270e6234ea683c0d501b23312656c0fb023932ae26a83cc86bb0f241a2835d0aa931e6281850512e530ee18d9062984714142808966929f01e40a547bf87463d4a3dec5050ee91eee180815c8e471c8c7ab838b1ec11cc61c48d2c8e470e5c1d18f4c8dfb1bf4508824f14151bf612a824b14491b860e9821f07b615e4158465f8ae242022cdc50309fe306a2c7c4cb098e30522a4c4cb098e31b227bc27d22650abe18d90f1055e0ab40c090d289df140c282850114f513ae281850113d5138e281850509fe2a3222dc6a91fb10fde7ae8f69072e34ca1a9c3190f790b962ba821e85430c0417f830314410a5e15082968577092c597423f9f3a42e417c422b81b2037469942159b4207fc75f420d8366343c09e8e4483db3a0468781311c8906ce7848d07027e38fa0d8c527096505ae2dd830d0e61048e00a80090245058628e86e082a302842db822a81f303e40b841018122105a07ccd1505f1022e16c90c6800305840a880f9063e3e7404b8169000205cc2a4858f09de06c4095808b0b36079481f82f9033209fc10a81011c69022e277808b1cf6192474185f90c063a1473f85a90aaa17d4391846882c3054407c831f012e05a400081731a2a43bc17c81e103ca42442cd84ef06a606642ce81d703b2192c322835506da42c407f84ef06a606c42c78549024e022c10684eb03da15d4089c51f094503e60a8800102e6044c04b816902c205c436c80f902c615242c781b10256022c73c8e231cf619243258e831d0217e42c180691d0a406473e40f982c205c436c808d02a200040b9811302d2025c17c827f020203e42a4858f036204ac0458e791c4639ec324864b1d063a042fc85831d0a01a42f382e51cf905a6191865e82c305440008173022605a419184ef012e049c17d8e5102c605ac17a816f0a9206c411f8ec1207e09147ef81610b3a06cc09780ff09f60aec32581bf18450aee7858ecb0c060fdc783423f841a195427b867106562b345be85b503c609dc16086fd0dba1eec7bb845b21da138c1478f0c82d30544000817302263e746f68097024e022c68a82f90b5a1a1c0f781610a463f7c11f84ef06a616740d887bf0c96191461181c906aa0db40b6800d02d105862f3816108d20aec78f416982d2253c0524c2382a200040b9906f187601e47f2494f83b237ec1b6808101fe) (ReplayFast.packedGroup 6 0xa4e0e0806311d60a4c47f80631fea14f447384fd0a2e146428983d312063e3441488f10caa053c47b852b08e21c3435c8fcd0fcd0a4e0318671031e240a13dcf1b1d7607fc6ce418f8a2e14f2031c0630706063a13cc1f71b9d06fe1c58e5c80c70e0c0df827900c506fe0df8345068e089c3098062844f1c8c1ca83ab07423d3a0fdc387072634a20dfc27b00c607ec1a381bf127a089c1418d2c844f24f41a383450c2624841b98226837f0a4c031c063037d0a4e13d84cf0c260d1c1a2873085070dcc490427b83f60e0c13d846b037d09ee1c1806304f307ec235425d8002200a113cd23044b0e7c69741fb83f6070403140b5880e084c05a41fb837e07061a4834b1eed06fe1a38345037e349c69683851a6506fe1a38345037e0e441ce8f4c837f0d1c1a28f5307163d720dcc95b08ae203a0d6c43f1061018e0318347068a06b20dbc3a3224906b60d68d23071a34920d6c399070e34aa031c3a100c5063e00c8011010103d604e875881af1cf41f440b98d7a1d7424440839006025c449407b8a6e3e52031c347068a0e9c1ca8f4a80bb184483440598abe163202bc0430f11014e28b883e8093410c7d48fea805f016420f80d707c900b6758802b9f6214ca013c17f0e55001e218846308c218543078613016e00ac0168dd31b46320c6408cc706fa370419f802f1aaa01640248d8702fa15940fc805312fa2b4c5098ad507a6143c21180bf02ee2b1c0b883311f9a3fc403d86b9004e00fc362870d000e03d46b54053816e374c6d18d8703f2159402b8db1066601740298dbb054e0da42bc85131baa199432e828d15a23f0455c405780ae017602180531b75015e02b81bf1b29015e6d185850cae1b4c7e5818f03223e8c14080371b7635ac3d58ffe8093368c230846303a636ec0248053870e32fa024c1b91b2a01046aa85850cae1b5c39a853b1fe23d0c6e684b11aed00be309802d08c202dc231802b198e0df46e086151b46183c6e9843100c201247ff8dbb0ac614ec6e6802f03f20bc46c3402f870e02dc6ca8061005e361c01d807b05a61b1423d8481010607046b58d77001602e2017c06105e100b6015828308c202dc015802d0c1e118c2fb837d00a6015c0308fff005e01746e18d971b7a16042ae858d00c61e4202ec559016e00bc0308fff0a7601742c1858d0f261e447d980631b6e36fc1a88fba80c701840e0800b010101762188d9100c616040d6402f80c23ffc017405780a6118c1be8461016e00ac016860f0bee015c02e802f00860a9c0db85571b86365c2c081ae805f00bc1c4839303f500be6db839f005d06de2ac837d036e36442c181ae836f16041c981b683f714ec6dc41b78a76364c0d7d0370f3901766a78389072635346a9804309a60da202bc461016e118c21885f700ba157c031858300ae16346ab879303f23f2c03d40638abe365c6c881f90b020ddc03d405d88c2118c2fb805d1b2e355c6c4805703a615746de405d8bee156402e8d911a9e015e02b806280bb156423185f70b0206bc6a480410b1a1e447f9853b1fe2354c02e8d46835f16042ac84630bee016403181ad9af20104824853b1fe2364c02e8d6e80c7089c0d7405388c60df423080b7005600b4309860f0bee01240dc805300c616040d68d890ab214ec6c285890f2206dc7f98d7f00ba010c7f88d6c836f1e4c3c88fb31fe601741a88d6d213a356a0d6c581067e02dc218817d0abe16343c987911f663f2c7f9867f00f607e46428d5700b21e7c1bc8421084606b401d90a7090610720d6c0651ffe36f203dcad314262b540c781911f460f4c2878307006e1d5c1f540638372370c6a78d8103f214fc4be8ad50f2a030c0df90031b560ccc12e405380c612fc1c9839f00a636da031c02f071214ec6dc805380860a9c2bc81bf0ca501460fc8d84805f14ec6df402d8c1e185423084630bee32f46d2855906fa36740168d8d00ca00bc1c48fff1b3500be30a846306fa36742fb84610c1e36942ac802d1b1a3fec017404980ca090c1fd402f8b0200ba016c02d19760df46ce8583009216243c88ff300ba1ec46b8404980c600be6b8853b1b42412402e402d86fa36741c483931b363684021853501020da4009848f081a13ea015c461016e184c307861508c617dc0db802b1b4636346d2802d072e00ba016c02d005f0ad46ce402d8b06014477087910e4242943cc90351fe61e4c2ac81af02fe10c419f86811e860124016807b1af600bc0e98d9a809314ac19587a10ab2030c42b81e304621bbc37584ed07a60f542de878b0cba09ec30d402b836e118405b86130c1e185423184310bee012411281ad0a7601d405b805312fa275c4ea896507a60c2c0ec81d300560b1401784991b9d00ae28783eb1b7a1d2424c86c30056057a029c07500a60b1413c824f03f607640e98d8e80a703642c08053067e37246c985591dc206bc3c8824b1fe62b5442b8f4284f30b1413c8ad314262b5456383d30a1e0fac6f9874915ba1b0c1db4279849607ec6cb8d8f03f2074c6bc41fb8e221c843c88772835b118c230860f0c2602dc0248225036e01d430a8dd31b2a14ec29c8dcd035a07ec13c824b03f21c446c386d30dae074c7d987351b763d0c2b184c520d509e656382db03b907ee12782550be22a720d6c0b71b2a16146e9833f00ea25f44ea896503f2))) (q (q (ReplayFast.packedGroup 6 0x2d7c0b083210bc9193644588870c9a04ac43c464d9116145c0bb887d0faa05d429e800f002e14ac1c0864d10fe020426486f88c9b205c0a787d50a2e154c00780170042007422e888301660dac87d809d07a6143c27d86b908de1c340978c7c8773145c0b0862f09a6129c32983b90a79189e16682cf10f9186e1918f9c8b9309dc2e44617881e05822f7c2cb200117a621a87ca81bb333406e8cb3199e037c6a845d588ae110457645d39fca25fc4c485b3131517162e28cef1d1a04f471445c58b8a337409b8e4c8b8b04cc0988d1a8b87025c4ed45bd83f6348a2dcc013001202ca2d8c6db04c9128e289835b1f6e134427c84a28b13143c0848159069e1afc35e873d0eba0fac276848885270a4c7e6442d8a5610f41b9842c8acb391471184b11c81155612791408a4b05d45f581730a4a2efa2a8c3d3086e1a9c39e868b01d20fac2138075069a0dc41e542af9d5a03b200dc01b002a0aba2a6c09b038e3aba29ac44117bd149645a86731bda2fba256c31d0cd112ae28b840a850b142c0868284893319240ea448f80021ffa241cf9d042512062c0855d07121622205c40b0cd5098601b858d0f4a1e4c085826088f3126c31f401180222baa157c011055d08fe008823e88d70044313445b80223bba163c011058d11460089094888b004488244238022171220fc0111fb510760088ee2881f004475b43f38022170a1efc0111f790ec60088c9e86a3004481f42f180224032169c0111fcd0a7600883f2842700442aa4025802200920e0c213202901667e48009076101562c2805f0c0e015402c41b980860da20acc10902b106b62c78c17098a30720bcc30b226d054618b84ac81070e3c1d48d2280f711c408483df0e19018e2658178803314a42994011802201ec00c40238616054200fc5b71d710066031801181060a74296802300323e5427e8351025e05cc0dc8ff90a4211a400f80110166008c08e81c1109a20f440f81ad106e149c263802d825600b20e0c1c105e20b4c49687fd121e04247bd42d38a4e131c299877b0ec20b4c09588ab0fba229404e817885a738a46b98eb105a602743fc41c19172250c4048935122e04ac084844d1c5106e6011801906a204bc0b880bb02e63e5427e829d081e06e445c89431012256c263812b0a4e10740e08532883b1dec3be87610d523ac41db89350a36245a0dcc29d1f2a13f40118019025e05c433788bf129206e405d8527098e14cc095877b224e24a2207c84d107a207c0d68527098e04ac299877b224e20c21a8c52d02f60a741a8840e85e3112c17844118a0a086a207c40f11ba19cc4ad440f8cde103a0e0c1c1087e115c3f9440f8cea238a202c445089611421a5c3971a490d2689b81090d5d0d1e22d877c868b0cb42094333899614cc3a79136862b0c447c1429d8046006400f85f1025e435212ec0c31641086e299874f1d7906961888286829b0c5414341138ba63792041c14d06a2200c041814d04ba044c1a48345108a069418388d7053a0b4410d87190d52055c7e6809113da244a16ac3210baa199a14ec33304b90a166fc89ef0915086e42281a511ae0cd41238845034a235c0a6825d0aa21534008801f1006093c7f7887520a207942ef83210baa02cc10d414d8106255414e88d706060974089834506960a1413682d50b420ccc16883350e321c6c35486f50d62099442284050a3e0534250861d052a09dc459414d82260d1c1a284bf09aa053470288f8880b0a044aa81130a9a008c00889310c7e04843108e4885ab097414e88d71006093c16a433386520b562f88874850b219c199829d11ae255412e824704d2200c43a832903c60a1442282d505a23fba16ac1e3048e255414e88d7060609741a483450e321c7436e86a7201e244c29182d50122105c30b841085ab078c1a4834505aa16bc207843101d6030c490428586061954288903b01361aa414287191fdd0f5613f84aa86670a7446b8867100609540bd81130aa215343d38f9507ba0ccc0b285e91c8d0a760d2817310890a0e21a8de2834b0b6c12e8271034a255418b833a834b0694141826f04b90a0e43382830136200a141c29d10ea078c12385110506224c18381130aa215340af86bf0dbe1dbc138894a853b17c412e41a58506224c183815502261534011801110060b6c19d83170626255443381a5053a1444132809b0d861f1408d8d611abe356c14681f90cc50a0e14080828227107c089851f0809044e08183450696020c0858931022612a40b988d705a20a0c1a3801900220d1426a864f11f202041ea42838106042c498841d108a004400c82830102040c26a811285070a0c20fc41d10890a0e40181030506044c2024283880a040c1a383450696147c26a84a911f224f43268079050634ba20ec10701051016498810b0105044e1a2834b02250f962908c4287ab345c1cb83a31e510dde32681da86a314947ca433392aa16ec43342f585b21012178c4570fd90b4e084890a85272c847da86b883832024220892482f30424783406382f23e5403188eb00c614e428a88e70a3220a428980190022007c3f380b3010242d404e843708f105e62d28345068e05e40e083c482f3070429e8063052623140bc88290022006404087e7068e0d1400f85130a2a23c485a88e70166042404e8d651ad2358c6b582c51969) (ReplayFast.packedGroup 6 0xec600186168023000c008435d80060d721a8c00308d50d26001845a858f000c16342d380061142162c00308890a7600190ac8427000c21141f58006107a0e0c003083906a6001840e830f000c1f9418580060f7a0c1c003076106060018cf882c7000c1a840e180061db2068c00305a5028e001829c804b000c10940218006009200ec135028239ea007c135027e339a001c003001e154c2a78183030a00840c3818101460d2400e81a90cb23b947bc81f51f2e18dc78785e08147028c001800f0d5e05ea051c00301c1005e04280a28007005c11e8002802f005c06881630039005e00b86f90382123c391867305891c8e46f867512ad1be613680d08d8b0c7c0bd40d1802e0344139467f8a2619fa001c00302e1005e19c8f9c8007005c00146af863e3e7210bc199042d1a4e7e68eaf15cd1a060ee804103ad15be2ce8e008adb14742b7856d0cc919fe268867e825f0034004812e87fb11041fe42858a360a120acc50b02b107ee1ca81fa836f0e6c0db401b801a006a0cac28f03290c162928a5284070c14101466b8a56438a116c2df0459029634380a48ca30bf4810464f8ada3bd2326c30d201d189e2b687b488170c5c20542e185c21bba051c03301460642311c61d0bdd186e16582770f1d181e1658ec08bc711048a04323864643e20e0c349038215060b4817a87fb092c06187bc86470c8c0bd43b9860e3f321bbd0fd21f50d266c1801c85570c04287815a84bf041c2d841f5830e060418c82aa83530b6400e41678c96190c158416386323e72072c327035240ea068c017004204bc068817080ab092419a400f801e191402a408184923b02007c05505b2007400780e10fbe05ec3ff869d0ce6202a007c05501c20b6400e817b01ca1914007869d11bd003e16c887d003a234c00780210102232c090810b099618843258e6681030b6443e801d11a605ec0408163113a005c0108181119e04bc09584c702cd02060c1800f002e060432884d50101059e7158ea5051e39d2072c0550c8a0ee402a80e105b200740bd82c9002e00841bb902f1f3a059c1fe812f02e20d2406880e5116a19c445d40e58aa6153c2f180e101ca06041938277066a1c5c0fa825e869319cc44c425f8ce621aa0fac25f06920a3c64b8c951af607d476143fd911e218c12a88af002e00840c0812f127204ac7118e6d051e3a1a1dcc05501c20b6400e817b02c7058c7ce437780aa038416c801d2275097e12f8f26869338c46af81ff1c8d0066220801881cb0d2407287d104ae20121a4c7df11b2096442942c58cde2362142c45f20e9097e12f81ff03fa3b1212fcd8b03f2369a0e0c3171f3906fe16d90f481cb095412d8868803b06140c3801d01ca0ce417c40e5803a038616d80558306003c00b8181191e31ea00ec17500aa005c010801d1132213c46f880b128a0c04097817111760344193812b01ca255a040c08103b10076070801d1072208418487cd002e0084097817110360344193812b1092039612d8e76803b0384010800f0236060c00b8181003a041c07288cf025e05c444e825f0c4e04ac3aa8e2500ea19240ec40e5802e0084097817101a20394338893e81cb14443e086b90df619c478f88b481a3005c00e85f101a103860108017003a21f4097817101a217c4338889480b7144c269853c80ab016c29d84d7001e005c04081bf1f86134c2a790810042048402a887f058a04240e0881680ab14ec26b800f002e02047e184d30a9e42040c1818102160b143f180e119b633646698cd519ba00ec2b5860711f601542d08ce081c3135c269854f001e420400b8fc3010214ec08582c511e611c43f1802106ae12fc28b807701ca07044128541050a18743118c8910b2038404d8d6681c3060c0c080e11ac6356c6ae828d00aa35843288d6a8383135c00780170102060c0c0869d0c9e0dda072c00f1cb613ec07080e501b635947208ddb0a8237941fe81c0858b0b141a48e5b073a394a1a4c38b07223952162ccdb19b20e1466e41bf80b6134c010800f0242135c00b888911da02043fa807902ea20cc2a08107037e32d202dc61b00b50a9e03c912e837f026c04e885f0bbe241a02dc021001e046c326851700b614f40bb82a70a821f344108833021606fc6b48349058a21221a4c7c71fea204404f882a858b1f3400b8021003a096c722812f039f097c0b841bf898a20e202dc021001e046c32685170a9e0c1c0e782c502ee14f42a087df0862041c15387f50a1644dc35f873d037e1fa41b3805b0fde0f4c1a4861d08fe1ea433243498bde1f6202dc183030238dc71e8fa5069235a472b805b01420d3c34941bf8fea153c007801708ba1f8c8408fc3099a0d240df8e56854f198c15342c582ee0b443ef41cf8042003c08d864d039e19340bb862705a222720e7c541060e145c00781cf0772041c6b0809b013a0b142ef866b0bcb117429e42c58a2e2174092c3210249073e0e782c5054f145c2a7800f0c5e179425382a70cff118c29e42c5839e154c00e836b0a2e008489941cf8a820c1c28b854f001e005c2ef8ff50a7a05dc22e80811f86198c840866b020e073c65a80791f0e23020e7c1071abe35a465a8d651ac6073c1628d6a8cd7026c42c885f00f219a626683488cc705843178401094d1506007801d0162177c2a0465784b60cd22f2c5530a9e)) (q (ReplayFast.packedGroup 6 0x3fe4428881d0caa0ae417482ed0b920b0440c82c906220cec138866f109510ee2818ff910a110a621f88c887e3031c40080c707e2000206bc0d7018e210c27f8527067a0d0c19f81b10ec61a24108877f091214cc08588190852214418e8a95105a10cc4174429818e210c27f866f109617c440a882f084e1f3a06bc1690852035a213c33f0682110406185330e96109a214c50906860cfc21485270ce606c4344877f0a6605cc46484410fc110a606383f1129a19c40b988d487e3031c1a1833f068217c4439891f0a5612cc3b3868b085e030c40040f5812e200206bc0c712a613fc19e8343067e06c43b182110912040c085889b02e6238433a895901160b12063c0d702ee234406388c30fc203d446443ed86860cfc1a0852b084a3acc25942b986860cfc2fd40d781ae12fc06384d302ea0fb41f882b9090e20ec07a882e857324ac48d80f5887a0ae206bc0f501ae3fd448680d71fea1fac06388e502ea20b426484871212144c29e890508620ae21f6c62711dd03d607a80c707da1f943f8843b0fb60d0c19f83410ff614ac09584251d6612f21f6c0f5018e0fb40ba8429114e031c45682b9114110a612d84c3059e0c9c06383ed04b60cfc1a08429104e0c0419a88f50e2e14ac7da842488530b3c19380c707da141c03c825b01ae0cfc1a0890d1076145418083350e2e1c6438e8fb50d521a9c39d8429084a03bc39580c309b6026c25f88710f82218429e8f991119141e03c84c902561cac0a586b70e7d130e1678327018e0d0c19f88e9105e0c0448e8335099204ac2f242b98a560ae21f6c455088623a207ac0c711fa03d4269817507d903d607a880685730d0c19f834109921cac39c8fb50ec2109c5a584b481eb035c48a8515018e23f41a1833f0a7a10c44918941099214ac259872b0e761d9a06bc0c707ba0ae407a80d708ce185a06bc0d701ea031c39a88fc87db24cc26686ae81eb03d42f882b9018e05d415a83ed06860cfc1a086610d4a1fdc3f887cf0a0e130c295814f096632bc3b846a5867e1cbc2248835102a130c1278f5d0c2a3c5a330c8e90fca1be441340f58be20ae406385130a7a10c40ba82b50c2a0fb433087e501ea209a330c343067e0d0435287f10f9e14ac264814f0a1e109465786608d4b0cfc39788150992093c78b43ed8ff623d4397883a857312fc0ba874f0be20fb432d87c709a6360c1f8832d018e1a9441388130dfa112404f82b88d4b143c06b80c70e5e1a94437888104920ca431443ed82ea12fc26983ed0caa1434391892b090e20ea391c4d302ea12fc063864b056a1c8a2fdc48f0bf51c8e1a1833f06821c8c40e882f059e04ac2958ca90ee212e2391c3dd090e1c8c1f8474f81ae031c47e81750e6b212c403872f889203d22f2c5e509711cae19e833f00f20eb2357c6af10951c7e10f82e50af219921f8c3f10f9d1abe24389328d4b031c47e89010f8e216a313c487104d0ae603c833d067e03bc1d6872f0d49035e063833d01ae1abc28b8175104e1f3c313825b00f2049440985b7013e0ae2357c6710e56035e357871f0ce21abc406851718861f6c06b87d68e3f031c22387e481af0c9c287833d06821f0431486bf0c02035a314c30105a2426c3e04627888e10d447445e58ed21c7a1f6c851090e24da063c0c708c60fb431484310c4e117448a80f502ea212a1f6c0c708ba10c431485e50fd60fb4338880c87db0cf428b812502ea1f4c3e780a10b6e143c1f687490d861eea2f2c62904b6179439a8d8302ea206441d873110391cd6314825b018e117421880f507be0c7444280c708ba18a448688a30e6304ac32845e58c52031c22e85e50ce224622f2c629018e10c407a86710e55031e06384d70bca063c395c17510a1179626b80c70bca063c40645e589ae063c26b80c70a7a145428989190bca24da37cc43701e91abe22780f4890f0cf41a180b887e30cf41a187f70173142c08480b92271031e26b86af07e242840638629090e1be4391c90901ea10dc48d4487921a03d421b891c87e31abc3148303067a0d0c19f83410a7a13f428a85130a3220b441a881d064e20ec26282cf025612e43b1876b0e4e084434786b7090e0cd40a5865d01be0fc237cc4c50df11abe35781750f9d1abe31486af0fee134485046af8a220cf41a1810922721af43ae8489098a1fea314c1770fc218a40bb817510461abc0c788e10e46428446647238df2131446846f98a220cf41a1810901723fda357c17702ea208c19e8343097e1344466850b021212243af86c31fee44dc47082fb07bd18a6231845d086205dc314833d0682238446388db0a1a16cc1f487490d860edc0ba88228c530cf41a085170146231c46d8169024a208c1ef88550a1e0bec2db83e90e921b0c7e640f5867a0d0487d850f01e9189e23188068c2f146429e45e5821213f419e8341013a31bc35f873d07d610dc49345e18a2a1792215c5290e2e1c7c7da87470856137c29942d385a605c22e1c9eb086627d22adc097140d154e1fa908f1fad153e189828689571f0489485c8891f0d041a1870688d7171c012445b8b3e117c1e74451832e3de431381e90049111620082e48847092c0f190592016193220fc12b224d10762e18b88881f103c083810b14cd103e51c8109170d102e2ad862887e7157c2c540038006102a1efc0030955) (ReplayFast.packedGroup 6 0x69c0c48c350b4609c40ec40f38226086c0b980451a1a058c2ce85f10cde03cc2818a9118c22be4294903b01361aa4031877d18d614cc1a484bf05b6194a15cd03b076e2b8210dc11302e60104337821a845b43bc111cde901f1086e548804516b631841fe8d0d15f1010684381a5058a1654143831305b609c40ee9079031a193c02086530c320f045a141e788ae1134628411383ce01140898c7708ae17cc631852904462eac0b98a930a0a086c25f84cf0a9230e41a881be84470c4442041e782e634340f341138be205cc2a7811283cf044c022414d84aa0aea089ca9316ba2bec1fe8c62808b01140ba814c808b0ae44e682d50226265c0f389ab008a05346c18a030ce209b45004113829a044c0c18a0283cf0ae44e6814d137a0b2c13b82d512da0c040a78327045a041c50182650caa144435c86290df61c2411182be808b0b5415c89cd029a360c501867114020b1418c85950c6a06842e8821906a636d430c80450806079a16ac2b9139a25b4180814d137a0c9c4c282d5048e0ba44d582cb1d820cd44f287190d5237e44fb81b1140209cc33885f314061edc01242e9930a0b5415c89cd029a360c501811304e60b642d082b9139a05346c18a0302260b14843805d0c6a0674045857f0ca6076c02584d716850b564b689bd0572273419382d513560b2c1748997022617c42f98a031402009412b87b71d822792174c2b9139a05344de82cb04ee0c040a783270492078c760833513ca1c5c38c87090d5219542708ca51bf23bdc501864b13ee040c331818e85ab25b415c89cd029a360c5018113132e09243388a01137a0c9c1628595059e3b044f28461030e186215cc177029b27fc0a68a03057225b417482ed139a19d450083b105de0b544fb89ab0c4626f2176cd0d05d30ae44b6814d140627fc4c2830b05d2273433a8a0107620bbc4fb89ab137a37e419382cb0d521c6419a82490be2265a174c14d14060c5c1748841132d0ba61748a01057225b40a68a0300462a8c4f242e9829a19b450142b9829a05a4501414d93fe19cc4e6814d1a1a26120a6c9ff0ce627343378a01029a25b4187814f0a0619542f889bd132e0cac0f181a5135609dc38486b90f8100360068356845b0c846c18c8916be26ac30e89f705a21aea0d8c4d31fe901be07e806e821f044408741138ce217c450040f58642177c10f82e50af2199a06bc5970c31031e2e69076815714740688664814f03d405380c70cde035c05580c70a0a0cf41a0811311a223840d8822d07e214740b08011024a16bc4638855092a0fa20d8c429018d044e06b80c7022606c415c822d08ae203215cc4c7018d08b605580c70a0a0d0c19f82e8836302ac063850506860cfc5518ff9087606c4344877f0a66115c22587ea822702ac0638505128e2a8c7fc843b121a24ac22581090a661a5408940d781ae031a053c0c7014e035e29385291239029e06b80f50156031c282814f067e0d04162859d00da08b4247874d014e247421284410ff5029e055814f018e1414247874d057214c417680a6845b15142a1833f0caa19e43e487950b1632c2036c3811fbe01b40b840d7845a03d405580c70a0a053c1a1833f0682236c4a085270256035c25e89590ec63fe4354870712660b8c89b422d815603d41168655018e14140a7833f068222b44538527091e1d341f6853108490fb605580c70a0a053c4568527057108b6063889f117a22dc7fc82ef115a22a443d84c1045903d6063867501ea0c9c45b8327065217c443640f5818e19d433980f485df3f4c18e85cd0b82120a116c0c7015637e408686bd0eba044a07ac0f5045a0bbc16788bc85df02ac0638505029e0d0c19f822d128e131c29388bd03620ae4095876b05de1c14160422d818e02ac1a1833f076218ec4a08897098e3af411686b881eb03d40638937126610ec49582c512361edc1f68433121103d606380ab0996121a063c0c7084e24bc49d84c5018e03d40638427125e24ec05588911bf2247c21786b8884f031c2138953076225347fc88d516be0c8443282570a3a310c44880ab0022244445883270c0d10be2958343067e1d842594427818e24ec48f80ab0a2219540a78343067e0d04295870f01ae1a2c09390c9085d035e05585110caa053c1a1833f06823d92055c0c70156200406380ab108605cc46a80ab018e24ec04b88910002035c2f8908c81af031c48f852b018e0d0c19f88b102563ebc2e440ab8156035c263883a8157035c21384b502d2130a053c4c71239008605380ab0041130e49b84c1128d12d621380d71cde131c4a3443b8996131c495442782e6035c263867311a10fc646884c11199044e19e834309fe122206bc11301ae031c0b489471276140c1f8866f12810fc648e87fb0a52109c2f8887085db0cfc1a085290849044e41d80d781ae044c095881c82270fc406b81730256227c09582ed0cea19cc45188b7022622f2176c5010a4e0d0c19f82ed089a0ba6299877b045b1d840d840d787e2035c174817301ae0fc4174833f0686149c25a86890efe1dac382868f0ece1bac21d84c30ce619d40b489590be221dc45e89270652093c06182cf045a0b02261c16911c2140c2998441119110ee17482ed82d2203433987e085d320d417488230ce6214433a83b110950ba621d833f0686149c25a876b0e0a))))) (q (q (q (ReplayFast.packedGroup 6 0x27c2db8206885f03fc1ab442382f610560b480e6868715bc01242318c3a123210dc329043508762788698841f09b4768420b8416083c17c419f833e027c04e8a1a833f2b8404d8a74831719bc00040f388ae313a073c0450152039c079821d18ee062c127819e843b096c0cfc177184103ce073823118420114054834301e6087420a80bb02e205d40938a9307da058c61c8be900f20b3c19386510cd20cd45d58c6d0e3618d426983650d62067c253441598c608741f68c3917d2116c167832721e50876180821c8687039c1a180f3015201145ae832907da2fa461c82cf18c6030c22d86a702ea1c74549830106690d0e0738231184103ce073804504623084079825b049e31dc0c5c5f116b903ce07380450462308462980a9031603cc54990fb013a143c35f86a70e7a0d0c61c85f100da31dc63185f3089e0f4c07783eb09ae009403a834d057316741e5418b81ce01141188c2118a62d740798a9321f6027435f86a703150a6e3a9845a843b05d4549418ba286318a073c0ad01520114073818b0ce217c457c8be7059e0c9c7f787190d5240ec25940e980f210f4074418b81ce02b4054818b03ca011418185f10ce20fb42f98c3717ce009403c82cf0b3a177410e8a910cd231ac1a48365033215fa10ec31f015e407417c829b0439062e07385f10152039c0568175008a19c421d8c5118c2058c28890fb013a0f4c21b8be70b3a1afc35e873d0dee41541f585af0cba0d346da84c11751039e056804501520ae420a842301ce0c0c0ba8a2d07da06c459c8b1f16a201e4167866881cf01140ba824f06520c0c1f6818b066a0b3c5ed8abf1792039c527418b8e3a1a9c38c86a902ea06c41f6842f14d2062c53f4415857202a421184151fe9116e03c912088470ae405680a9084619c45ad4423808a093c194830307da19c46308c3717ce030c03c843d059e428a006c00d21010ae605680450152116c241842305721ae435f86a90dca1a9c39e8719090e2d045708c410652093c87b4487890e2d2482c8aa0890f027425a4423815202b4211845a814f029c34244238906011424a848702ea286c2118a7e8907120c022851109862d04194824f0c5244ac5c944c38a2243ec04e86bf0d7a1aa4353873d0dee1c6425a8b4907a610dc82a83eb069a16bc1628b1f0b2a36d4587865d0983041c30d44b586060ca41279143066a0b3c5ed448f88c60fa2241c495091e0c0c0228487049e05d453f8437058a293c2e882cf066a1c74353855504da06643cd445b815a0114054848308b512ce0ba8a90892b05d453a448f8652121e0ba8a2c890719c41818c5116b643ec194824f0d521c6419a82cf17cd116e0ba843b8ce22a42056c2310159039e061807901cd10be81d8ff715e110a626b902c867b14243108f0c846305dc05440ad81e602a4056833d1806118428a853d008a29742f88b2f181a030c20a8acb2076092c0f186b90dca08c41958bba884f3dc407444158bae1184323826d0c310cf60228a5d067a17c459743f18496078c32643c1813a11242668588867b01b419e8c0c868701e47e7433d818614441db809d086e0f4c35f86a70e7a03a41f5807500f20d345fb84631da502b605480f314ba307c1a18045067a300c2f980250b3a0fb45fb80790782024473586bf0d4e0d4c30082590c0a2b2c2ee80ad168635021f6c51507d90f0602283c1159640ec04d82590d7e1a9c1a943c1808a01e42f980250bba0f0413286bd0d6210540b88127028e12fc1f84415847a3bc21f8c145028e0b24266856f18290fb622e83e989ae14f21e0c103020e2dec7c58c7921cd0d0e1a18a5c86a701e48ab4343983e01145978253067a300c28a8511181a17d483480c3088616ac7f08acb067e024420a845d17ee01e407686a30d521f047fb826516f6305408183418c6e3bf219fcf731cd50cf628883b7013a16cc35f873d20aa3032079c1750153011405480f30be20002177c35b09aa116a170c45f09aa4132079c0a901e630740228097174e0b4463a830316b20ca412783350e321aa41708ea3151d0b860548c7501e63074181804516b20ca404b8ba705a2093c19a87170dca000462f80c3058a08bc1188af703c20c7c2e8826d1f41086e1938b1e81530b8433982e1043603cc05442d586561722054c0a90cde17c460f414d815e441a054cb2f008a303422085290a06044c162806d0b2a2eec0a68acb0ba202a41778533097e163c26786330ade0b545fb42ef863e2eec19580c30a521dec3c086e51f6a1a9c1188b210bc60784601809105f2407486b870a81530b142e890870b2a091c30c81990432076483c80a916860eec322857e829b2cbc19580c3088214a42818655061a05340f182310dde1b9c37684f10cfa1d1c34682770a66178c5bd858f05db024461d42e981220d341f542e1808a03cc61082e10cea31da170cc210be217b4036802516ba318c5f485950652093c294844101860b3c1178afb04260aec17485330856137c170833485d312fc26785490ade30e41a882d586be0f2c0e4857e85770ca43bd87870dca1a3c8898230845f093c19481e320123fba10dc0f302f5044e3378673183d03ce02280f318ea00040b985f118be2a3c5ac80c30226153c57b41138a22025c5d387c10d7e1b7c35c86e5061e026c12581e301ce08bc100807500f2) (q (ReplayFast.packedGroup 6 0x1d3409584bb096e3ac42768473016e1d3c1f582db08d237146d686470c860b346e38dcb09021eb42054113822630820f7c1070db5031e063808d811a189a063c08d0bda17c4280852d002212d429384c70a6605ec3bd877d1f6a1d8436e80c703de19a405d8171024e1a1c75884b706d611bc27d851f1396097459641ef93922cac60983f11591031e26385010a4e14cc3be87270ef61d8437d8fb50a5a05ec244831f136626444e4812b06560f4c75884b70b92272c2378799134102362f6808d004a18b4063408d834a1e7c263852702e617c4280854f011a1134299877b0efa1e047da87610d521c9c353875f0e0e027c0f780bb02e2049c25b84ed07de16ec542825d146507be04f8b2101d6092c391408d8a9e17b401285950f3e131c29381730be214040468171024e1a1c68a81ef05f20cdc13f85330866097c2e1427f898e149c280877b0efa1d843548eb109761d6439f811506e63f642b784d512c9023628080bb1b32023413f82f9066e0ce43d085330862193c30c47a18ef61df47da86a90cd21cfa3cfc66d01cd1e76263841084bf25a44d3825f13711e6e31b816c8f3318dc08b816c8f1f04ac758407b829e01ea3c5d05d07dd18863108e388f0b040c17a47798256097a3b9c12b0955097e166825e8ee318dc632476f859e0b0a385c251049e2822126c70b049901be03781708e0f285c12e8a0a891317c416285d1210e05ec2448b17025612dc237826d0e0d122612e8bb71dca04ac19585c916ed0b5609582d485d32b443378ace822b25ac7ec89828223040c08a81110292049c16942e382560ae20acc14f08e244dc0ac810905c505b628f816d05d212a21f0c4d500ea0f32171c48905c60f821a9cff906a51cbe3978c088ea71f040bc8b9088b71d4c50a43638996122a15cc2cd08b501fe1b1807f05711db650f8fc700c62bd23afc3b709cd1d664ae87c112ed1d564b0809f141d139e3e08fd9157109866df8d691b0a364c6e68db90b0a0e24130448b889a0274084806302b2139c27286bf0d7a1cf43ae83ef0eaa122a39ac44d0a521cd23aac5af0ea91d5e7ec80a1038d170e22685c28eab187483b47538f822aba106c30f04191d3e7e3874a8e9b0c147ec8ac28e9725c47ec89888e7f25a47ec89808e4728ac7ec8a9e898719d4261470f859e3e9221dc2590875114616c84508e171c2c39146e784da1baa334c4330dcd10fe183866886970d2c21f44c186321302056c65b015919e617e8678831717dc0c544798af211e2130c55d04c11536185854c80930e7c02444b5896a1c3a39cc2cf010119f6299867d0f0d1cd62998ead013e092c8a1472f8cde301a395c10916f11c8e3918b3304b22a6a391c25304962b3a38ec32706522c92387c9c708662722385c25b0d3609545524707833238d410c46f980860d9a06dcdfd01b6343a375c5d715b1154604e85510d7d1b9e29487ca8d5f37fc68880d31b451a961ec905a80c7141403146a38806086234cc4cb15151a5632983c5079a010c73e420d8612290a0d9c20d0366050c0a08cd687f701841fd468d9c8a3c240998e808d13140c2808b468b332d543378b56841f16641074685857614ca33ec68f066919e6184830714c119a613b81071859198e1d5839f1a490cce28283328c7b18f4330c9d10cde274a31ec6750ce62822313c52d0a81188e220845317e5186e22084571821185e1e280430799181e31a85950ca517ee1938329131d17960d0863c8b9b167432942b38566435a2e0c32706522c722c7c24f1461162622b844d14f115564d18439134d152624f82188a8b39142428f128a872fd452b8df916e50d861b083ca8a63072410c451d9f1e25ac08389a8887f147421f843313d114764f9844b13c1141e1e683c70ae20d9a05ec0bd017e2caa278c5ab011d130e3398c5889830bdc81243d98bba172c012418587b206121a5c4570882113462242179ce606dc1a58f4a83eb085c0fa44b5888211345ff448d802209ac0734121802a00240904423827a03ba1a9c4cb18d5079e6e28f1d01aa3852079c0f303ce31ca135c26b02a1004607384230022123428b846106a614f2246c04501ce108c00887c7096a067c07384230f8e001c0c78353858a190c2e6808884370b440839114802312d410d80e70846145c09287b707da0044243802520d20f5c763800d06ae41f47d5421b8982039c21180451b06086c6288c61175205d4548809d21f6143c35f873d20aa16bc04481610c3a31ac2f78be6843701140738423098212d412d821b17a60c9c261421b8846039c02284c1096a086c2f980250c5a02242ba859d0a2e04940cf8d83091a141c246825b09e20cd403683528a0f096c1738327149e2afc87d90db08750d4e227825b0e321c7435486a721f60d4c0778a6900ea135c1e5421b84b6086c261825b1b06145c227821b091a13c419a87190e3a1aa435390fb145a29fc092819f0aa913c616782d116d5133e1908b5e8987360c5c98a75060218a408382d10a160cd462487190c5e1aa4644819f02ad13060228c1f1806108c26080e680df01bc12244c182ea2974287809d0a2e0f7c09282fb159630345798fcc896b05d421144b3814e1b5a0d4c1a90ef112560618292891b0c0417e8a3e890f1edc0b143bd877a058a241c69d0c5a058a087c477021d116e08581488877) (ReplayFast.packedGroup 6 0xfbe2e786350b2a152c1f280190a6610c42298619185e40cc0e2835c87d70cb4008437594aa2f3c7678be4868f0d4c1a34363864a0be21a9c3530cc603ca1a9c399074a0e9c694434b9a6a0fdc1c98d2a868f3afc6994345a15639f219cd07f0c7d07b62d5849a81ef03dc363400f83da003c711813919ad0cde71e8e210272335215bc12f0bd50ace004811a852b11fc35d42918f6e0b12118c30b0ead06ae083814903de06ac35641f3864e0bfc19a8719029e041c13b81f2840714842e38f6f0cca0d3411841f38dea1aa40ad815705220a5427081ff03e6080a155c4c51f4908b61e9822c850f095c760426b8a561a0a12fc1030f1908b62958df4839f144c25241c18b2a174430c419f8a560a4a0b6c7450669047628785b701423f6439b828281e73d547b483a11a69031669082270b79018e005802d003e05cc031400b801600ae04a86268017025400f800b0a4e131c015812b0be2031426f84dd0a0614bc2758689096e311c0618c9d0ecd031609584c70a4e031433982cf13d6311c5a38441049e030c34240c58a4e2ffc59484b5066e271a015c02b176902560b9802c80c7130c397402d8006104a015c67317b1002e62986731805000e00f8095045a000c7fc84fd001629d44b38527098e162401580c48017025400184fd1ff208b418b801f00c609ac01686311fa60b5c18a81c10aee433415886cf023a002c004812f039d00b62638527005a1aa43be834b0a65018e00f8095045a3fe4296848d008a03cc624819f02da018a116c66d012b007c1168311012a29ec337828714f1025629680a9098e149c277801f04be19bc4f584570a661df43548d0d0129097e116831504ce14b4054801f04be0aac09584c709de2d144f4852706960cdc622425f834a08b629680a9098e13bc00f82b3045a0aac166812b04bd0ace00f852d0152149c26384ef0be2153c159812b056e259c5388a2908820cde061831f8a660b76893877a856f09fc5c78b09134a0ff455742b3936e292c58d8bd107fa2af212fc1ef04bd0aae5eb866f17b109fe16681ee84bf29e43378a7a845b2e643378b9683df07bc3e041ab89ba3e12062ca4b018a29ca0b6c529188105660ac8a3b021629ca0acc10702122e420a8c2dd0d7102565738eab13d500b63a9845a803f140400f832d0ce619d4016809502d231dc29384c70a4a0b3c09581510a661dec3be877f0df61d8439386b10ea23e4c25b8149176231c4276846f02060c6c3cd415182d20542089cc5d17be03160958f92811b0b4417e8334805b02340164095868a007a016c01f0ce602542e185f10ce6140401684150a4e131c299877b0f0e3ed434780c5154e2c9416785a713390316089825d1316270c1678054805b0b142ca9087065a14042e880110a4e131c299877b0df600b45928327025617247728b14805b140429384c70a661e1c347877b0ec21bec7da8329022a0f4c334825d084a03144e18373059e04ac16085c913be3e4c16f802d0bca27f208ac32913ea2f8412782cf02563e7a089caef00aa03ae1678be0818f0b6415b405585fe0ca402a4095803e19cc28085f101ce149c26382c5012a0a840638a2114662a1452a8249065210cc167867c818f131c2938501018e14cc2198b4f15de170439c8be0818f1df435482ab09ce040c0454095898e149c28085c30a6602543bd878714662a1452a8fb50df61a3c19483d304ba109433482cf02561dbc1ba80c505821ddc85e40958602131c29385010a6610443bd877d0f0e3ed437d86a90d1e0aac3dd8fcd0206024404a802d0c6a068418c82b2805b2dc458a8b9f059e0c9c095876f0cd20cd40d58776803f00b40b480c7003e044c075866f178204ac0168151098e149c28085330ef61d847c984b7183611bc28f84fb1d8e13c40b8868706d503ae063801f005a054408980eb022a2b3a0a8c44d0c79045661385bb02aa0c1409584c70a4e1404299877b0efa1d8439384b709da0fbc04f863c81d7031c00f8113005a0554182812b098e149c280831f0c7a1134299877b0efa1dfc3b087270d623e4c25b8c1909da11bc28f84fb1d8e13c4012835102e216740cc816d020642741aa81490592076a03dca5f0cde2982016c413003f05cc03d8ff90a0209ac016844b003e054429384c70a661dec3be87810ec21aa439386a7022a05647588127025605c45078755017609640754159949a09fc50c4115822a1e3c4b0415180f609ac016801f1ff214040228a1b150e132c0a88267145a1cd453f401f88963fe4280801f0a4e131c29984110ef61df435482111fb2056408a8ab318de3f4c081808b0381007e280804506c62bc400f8c5a805b031c03d826b1ff214041168a9115161a644b883050a4e1134016422d8a0208b429384c704be27ec3a589c10d7204ac16ec7611f2508b61a98501008a122c63541e983d208b212fc44d0a660d1c3b6407b82e6140403d844b0cde34340738527098e14cc3bd877d0ec21c9c12f897314aa288413fc09f025616dc3c5425f8a02149c26385330f021a9c3be86a90ef61bec7ec84e713162b1418a869318de0274095824705ba0b7c21182c080f7031c2808d0d0bce039c29384c704be113405b874b080a25c450489890ba61ae435e80a10caa373c3ae807b09aa27ea12fc4c70a4e140429685330ef61df43b086a90e4e))) (q (ReplayFast.packedGroup 6 0xb7617486750ce62c0203dc07b0cea19cc54c42918522172216bc0091f710aee39582af820e042c52d42ad9782089c5dc427f825609fa14dc527063d0a4638087030d161da4881428597f619bc5fe427d970219bc5bf427983820b120d6c3b1035908fe28590ba81af173c06b422b897e0d4a113c5090c4108960018b10803f0f7400f421587fe154a028c225042a07f402842259dd609e479142099df63d5c0438e9284033cb47a284851c9d04b60968c1a83f702844bc41c78ade0b120d6c5f50b5205820ceca3315462892096c66f1831033618581c71cfd01be0968281000601bc0ce831b041203320cec52d02f60a04001806f06220b5c11e833a80df01bc096c19d005901be0378281000607ec18d852302e217cc16c812d035a167414e41fb8a5a05ec037828104ce000a0ced10f00c501be16c8281000607ec18d806f0be60be401281e9033a43320fdc315082507ae2d98282818b3484062822703f608920f4c63502c5036e1c88f60819f08ac06d8d9e819b03340678241047d06b611d81db033a058a096c1c5039a4462037c2f700dd046654c8259144102a6125902880ab26442208b2a80372cd43378b328007000c054801b003e2c2200dc0030152263400d8b1300aa14b4551818b162902a602a8173005a0154551801b000602a44cd866f133902a602a8d0d0a5a0154001801b154602a4263852705ae0c440b9829b20d217d41eb85ad05f209f408c84e30b3214cc238877b0ec212dc0958b230cde2c9202ac01b00060154582812d003e2ca2096cb330cde0f9459a401b8006006c0b981a5131a2c2c511802d0a5211045518b15061e0ccc586800302e6288c5518b15061e141458585290bda0b141a88b03161e173c09584c70a661dec3be87610d5212ec0968373160d006e001805500362c120a8c01f172d049e04e809b155d000e093800300aa0544686841282f307a42fa4165973e0dcc5c6415182ca1054263817302d22e042818151035a2dda0a8c4c716ee2d940618441083d049e001805502f207ac4bb8c231342257c022899f005a0c2c29384c702562a8c4d881270cde26a44d782c5030e269c2ca863306ca0804299843102a2135407842018ef61df43b086a9097604b41b989a283d7000c02a81790a5a00b40f58201154602a412f81491572062c55b41498a0a131c2938eaf0d521df40a4853284bf097c5224201800601540bc841283d701540018179005a14b416282910b2a05ec05484c703d614141008ab105ba2aa2100c50503c6092c04d830b1d561afc36f8201031209c416d907882f305cc0bc8aaa84bf19bc52141eb941a28f40898a3482f305cc4d08b77082a2d94263811282cb05cc4d0414988ae05220a8c55508a611045c241178b2e433a063c151226d000e00180c682270cac0b240d788be035a001d13502e6000c296831500ba3f4c0548527048e0b5c0b98311034a17d42d685ab05f209f408c8113055a045c12f812782563e4c3b186a91fee05e44c5411793f619bc4fe411389c614b40548113024e05c405d812b0a5a0abc0f583fd022e1dd42ff8bde83d72b140c58ac28227138c29680a90a4e131c14280190a66175409b84571d5e07ac08942858ef61df43b086a91d620a1453e8eaf15d1046631b8d4b023239e481190d8855b270c33789c0850b11040619126835b1dec00c41658496078c29480c3088240a437786ed09be1d1c00c40c780aa0b6400d82bb0a5a05ec18d8165055a031c0cb90870b3606b416f82470c7a0064756828485bf065c16c81d720e21142142c2850bc601d404881db20e2187c2fa42ad855a006c0b2852d02f60aec126866105be14943378bc085bf030c22082bb00c6148c263831b025617d489385ad0b561a8417c85e305da13da156c01b05760ab20b2c52d05760592156c52d015105964e48c110316304a047cc110cde304a00dc52d02f6421c18d82c50c6a16542a582d901160674163860700360ab40b281d703b613641b684f70c2240cc047817085bb04ac22080c305ba0062157ca550cde0c12142c44101860abc00c425f92e219bc4b9412d8a360a141ad812d09f2097c25441158cea045215dc31d0c6241a4333429b88ae11045a6414988822e7209bc45708822a0a08bc1e30a9904563398b6281db19cc5d840558cea0152063c637022e0bd202ac67301da0154504829b135d015609b800b0bf60cb4296899d138626c416780a902f6131c09580c70d5a1c5c0a48055020640744c540c78df61d841608eb104ea031c4fe40ed8ce60cb429680ed022a15045d84115822a0a6e3188c430d3a148401641158a5a018c5f78b63064e093c0548527098e0fc4237847118e2146c76385f481db03b408a813716290456005832d0a5a0f945928327059e2d3c054817b088214a4263812b022a00643bd877f0f0e1bec89386b10d1e0b040a582df19410456263832709ba13fc1f88b5704aa411c55340ed8652093c076813716e204541678b9f01860aea09bc00b065a14b419141158a5a2dc45cf80a9088214a426383f109ba14ca076c24f00160f9414d877b0f021e1c37d86a70d1e0fac26381150882030c15d80ed026e449a14dc00b07ca093c194832d0a5a0fac29384c7058a05ec036815507de137427f83f106ea2f84061829b08590fc6167812b096e1dac34787051f3d) (q (ReplayFast.packedGroup 6 0x5d452189af033e2ec428b85df156e026c5d4820d174644e435f86bd0dbe1d7411f861d0cca16bc6fb8487162508365d482df135e05d4521819f1762177c55b809b02c2134c0c7845d080e2e745c584c900f20dcc662837d1b7d067e16f817716fe26bc5d48b6f02560b7c1818327059e05d4521820d172e43ec35c86a90df61c647f78335156e091c12782c31626069c0f28245173a02ec0cf420d85be2dbc0ba8a430a220b3c1938303175204ac106841f1626093c19a87190e361aa4358815b02ba040c04884a3171613244a7441f85be083426985130a7a11741a4816300da2e2c2ce8365018a129c20ec03f168508365d18b6f175204ac26282df02ee05d45bf8a43041a1c3a20dc17716fd000e0018a88882b000c20e441380064232208c003137d102e0018998880b000c5b043ff800628121fec00318ad0fc60018a9687df000c4e743eb8006279a1f0c0030ced0f56001867a8763000c528437580062db21adc00317a90d4e0018bca86a3000c5de434780062fb21a1c00313f10cee0018be28667000c5a9431f80062a3a18ec00318e90c6e0018c24862f000c602430980062fe217bc00315690bbe0018b9485db000c4d642e980062e82170c00316f90b7e0018bac85bb000c5d742cb8006261a15cc00315810ab60018afe8537000c571429180062b32142c00315f9097e0018a1c8457000c535421d800629da108c00314810816001896e83bb000c63341a380062a020cec00317b906160018c0e82f3000c4f841518006281a0a4c003145d04de0018b30825b000c62a411980062e6a08ac0031879044e00189da8223134425340c99d9a0324764410f8ba23bc207cc1e51bde3e6a079c3690b26010c66140ed8ce2311a060c301213644e205fcb9d045a2e8a033c003159a30946028743166100ae1a3822b005603cc1ce8f5680570ea43df4001800600ac0008066817b02f4001841a817b000c4e789870492266204bc00317f2276c1278b3a80cf019c50340958e162672047d0592016081203dc0030ab501be001809680cf000c3388a0480c7000c0008998805b000c000402b800600044e7401f86420ef40bc4019801627ec12a8af48017096c12b89828007006433a802d003e002c0768002803300ac0058019000500ae016801f0016054200fc06f1a1a00ac00f802d0016019c0b980e70292097a00fc02d0016018c0018487003d019e0058ab70cde2ae2031c00b135e19bc4d8401f8016007c4d2402d801617c400140218596068a00dc59f08be0bbc1ad84d5021e0f1403380211fd206147c440198906121c016400b801602f4313400b817a002c31e80630022006c03d86750ce60bdc0ee87310032091c16e81e50d4901ee00d8221001602f400884c70a4e018c31e808f0c36025403d80c10cde2f0409582cd017e13742cd84b706921dac35b894f022240c414240bf8256131c29380be8183131c2938c27177e140c09582cd017f14cc14d877b0efe02fc18f401b817a002c008863d0036030433a824f0e620bda060c0bd0016006c008863d018219bc14840c1801602f400884c70a4e018c31e8c27177e140c13b812b059a0cac17685c9025a1c0c3a386b50a66052c4a7843100ea1b34142401b822a006a00ccc2718d209542208018817b343401580f902e6002c29680e70a4e02f406084570316131c04a8a550256044c2718a8d0a663f7415c4113831605cc52a82cd01ce04ac08c81630b3a0d24089857705b6099c3298e7b03be13543d9411385b6099c76540c1801605cc07380bd0a4e03e411081dd0a06131c0898137108e2a0c182853302560b343bd877f224e1bec3b086b1017e030416184bb096e052c388847500ee12ca089c2df0a6a025207cc00b0502044c18b85f50b5a03e46cc83d4822705cc196800b0a5a039c05e821108ae062c01684c7012a29545108a8502260672108c1dd06121954108827705d20cac16f8137143e087454140bd817a19bc4b982df138502f605e897084232b0c1828b2307fa2f7a0eeca9905be2fba0a6c5f3068502f616f89c080572a8c01540418be2010204ac5270f39002e00585f1210e0b142ca809504e20b6c0ee868101ae2d0a02ac6530af60092005c627001500663288b4b0a4e0b2c18e81a2801714b42f882c502f6039c03685950a4e053400589c913a626444d984c70a060cac13b82cd02561724176870313961d1c35a8533029610c421c807519562712005c5950a96039c14885030016131c2e78055176e2c5c00c80c30ef61df47da8211085a0ab45d9835105c101562638527059a04ac18d832b1656015400c829b0ef61dfc05e831f8df61d8435882c3096e12ec0a5847500ee009a18dc12b059a09dc26385270b920bb438187470d6a0064299814b181610c41f08622843b030c0f1824b043a2542148c527166a304c5e080c306561104263812b05210536339831f063626740058731048e09240a6898a863f0bf4168800b098e0ccc220833b0e622c9419480c3063d0cee1238255049e2a9c0a6c19902990cce5a78be10647093c398431d8ca21c5c18e842a863f10ac19a431d89621a420d1c2fd03450c6e4e18673136509f63dc833c82a301bc13e40ed80de03b4243815081db03b45bf42f7977e19cc5f742ed99363ac216fc50505bd0ba65b18a31098e1de216fc4c704fd) (ReplayFast.packedGroup 6 0x8ac0718a6f0353145c0d440e38456038c0bb8a5681c725940718a690cb63e342f88a27049e0ca405c8a6502560b3c06183350e2e1b9437d8f7e81c719c453640b981722ecc0bb8352817308145e789b50172038c5e18353060617c458c8175179229240d58bc4817308145e780b901c719c45e640b986a62f2428a86551fea11840d88187178a05d425f8bc70a562924071850908e2053c35c80b907a21c32102c3531b062d9c4da8175149203ec0c18aba81f7041c17e82550136055c07d86bf05ce3e0436f820702c616bc0f0c62d011106fe3018f248017002c4e541b5805a044a0bcd037010d03360b9806382f634340f082050596104403182ed019a05540bc811d07d62a8c02281510a2216d40ee8343036a0cac205834904fe12fc26481bf022506d60aa8179023a0fac55181510a221dcc02240cd83c205541f786710a820542031c411019a0c9c19583ef00c60c52066c1e102aa0814165830b029e08641f583e502a2195428886710b6a0fbc1888315048e018c11081e3019a024483485f507ae16b46a582f9068609d40da8ff6843307840aa82cb078208120f0c04102f507766fc87c3067906ae2958494826f0c0c18682908153196c03783ef08220c0c167832702f60cd438b8761058a039c2a5863502f204ac2958f9306860b64163407b80f602a42a04115830a030c09b40a18696028414d407b81520d1c18d815100f60b7418e81550be20c8c20240a982aa06ac0b983f100f60b740a885f103ba101405481e103c60ab418980e984460be2054c347080a0cac06182cd04ee0c1c083814f0de2062410c81570d721afc3728fb50e121a9c05484e901d20ab412e81150dce0ff210cc091013a026c1fe82ad0bae09bc10c4005800a10fa0dbc17304bd06ae3368155805a02aa06dc1550356036c0db8d2c8143107c1f580a10409107e04f809b04390aa60f8841f0552026c5314425884a04fc09a8cb6884b356409c8cb485771a3400ec01d1c4604ec71f42af85760abc51b40d1833e041c06844239b7e3d8c1f38f4c883f0d2c1544419979a29b45fd8c31064e0302035c06b03b1101e129825b16590ffe227834b1acd0fde16782d106e903760b780dc875b089412782e0869b0424174434b813a027c12f42859802027452d421b8bb211aa10bcf1d1ed2074469941ef89ae0f320dbc1ab071e34ea0d5c15501b60e941c68d2e81b70ea41d380da82ab0d2c1fb83ab072a3d7a02ec05d0982176a07bc49701ed020e0aa8217036e020a0aac21702aa0e741c28d2e82ab34a41c88f4e825b0554603817702590556096815502ea29e20aacc51060202ac0968bd7059e0c9c09582ab1896144c0aa819f09561944288825518b20494572415586022f5c1678c5102560aac625863b18b2055426482a71855055605582cf01ca2b941808c5102560aac62586370f0a16c207dc301043503460cf810b151502ae1ff8155141201140bb89d1015627ec6c18169033e25c44e082cf098a04ac0d540ab83de0ffc0aa8a090a2e3fe40c781251b0627440ba8989033e25c416889c103e609342f980ab01a23bb425384a100da03ec14e811b0bb201fc23341ef89a60ffa0d5c1ab09b607ba0aac3ff02aa274418189c1008a05d44b882cf02560aac4fd84d307fe05544e88303008a05d44b889c1059e04ac15589fb0a2614f414283ff02aa27440ba89710a2201144e0812b064e12ac0cf8467054f1694150c2d90ee10a161ff815513a205d44b88511008a270409583270956067c16783030a2a0fb44ee84c90b623e9408189fb09a618dc29e84a713e601b420083731e7d07a628b84ac82ab05dc1ff414793ba2cf41278bfa820b10647c8817081c7292489c8bc681270b942a44031804e19c40188175004e00c46c18afb0542097c562898b0836262c577852b158a1c5c38c87610d5243ec57383ed15ba13243c1403180de0b2a013c285054e0a140138177159d009e0a38af9004e1ae435486fb0e322b0c1938301065a04ac16785c9066a067c12682d902c607a42e6402795860c9c180828515f2009c5808d83033e04ac16781070b921cc40ab87031312037c35a8144804f09940138107033d009e1328e6b0062040c56183270602051c57c815515ca042457a86372062129c56d834d131204ac1678105099201e4049894f0d5a1acc35886fb0e761c6c19a869b01c60eb4013876e82ab05541db874a828f0a1457c8147054f05d412f4147850a134c57a84d715b612fc08482a7033e360c58082650d7a1ac44c48079028e04ac56142a7850a134c57a810909ae2b6c6fc81770d7a262456786b105a20a9a12fc25f02ee284412f8a1b141e04ac1678327083e28841508671143e17c41628a0b142e257437e80c30e620cd450687170c6a0b647da87610852101a20fc25f141e0c9c50d812b0a2e360c1ef8a0d05f6172437f871b0352287c4ae841b864e0b3c32b41a983520b12203c66b14250f0608e817884cf113c80b406384ce09c40bb8062877f39a475381331e8d0b7e13b8107191508fe2b885750c3108361df80432101067e16f841b017f067c5d180bf1751067e16f89af02ea290c1068b9721f61afc39e850f013a067c5d881610b5e41545ce40bf85be26bc0ba8a43041a2e5c87d86b90a1e053c23d81090782131408f8b8b09ae324c05f420d85be)))) (q (q (ReplayFast.packedGroup 6 0x3140024063805a000202ec06f000100861a78004803f12ec27284b88003018c0b98021003e054400080a90be2421c77280bc804303341f782ed00c6007c00085f1058a01142ca8411210e1cc412380bd04f2043c2e8820f033202bc322857f03b20eec232401f82d2018a002c05d003e2fdc05c801f00ba029401080e3000a2ff4288830f1f9a027435f873d01ba2fec0f58bf281bb029401080e300ba007c0028bfd061e3f3435c8fb50be22fcc8418b26814b007c02e80a517e102e600f805d1389029600f805d17e614ac01080e3000a2ff4288830f017204ac4e280c717ea02940ae815b20763a8c0488103158e2dcc1ec8340814b007c02e83090042038c0028bfd061e2fcc29580b90256031c5fa84d30a2a1ae435e86fb0dee02945b982df087e0b3411982d5031218741618075164e069c0b1859d06ca15fc0ec84a107b208dc01140a58d721d8400f805d06120084071800517fa0c3c5f9852b017204ac0638bf500b610c40d88bfb09a6271428a85110caa053c31b80a51fc611bc25e870d08423f8417a8ac6814b007c02e830900b610c40d88bfb09a627145f98515000a2ff401080e305b2053459385f520d2094c06185ab067e1274080409788e209aa002c005003e017411c8308800b001400f805d0612008407d4005803e01741848021000a007c02e830909a6017400f8bf50612008429d80970a861af43ae80a508e22fda052c02101c6007c02e809716e6043428587b70406009204bc01f00ba360c184405d82ee0172040c09d02a5017602081b480633234651402182e6007c0ba8308803f025c05c805d1b06007c4d180a5006202047d380210e361ac404b832d097e134c4ec82e30021017604b8031017219c4072832901023e9c02e84d318660b3c060814280bb00c407285f700ba025a00fc097003e02960ba8004803f025c0188d83017202047d385f7065a192c00882cf0256044c00f82731cf614ec0978ff1014a0372089c097006202e46c1864b059e134c0408fa70bee0cb42ef817504e6047c2078e3e81cb02040188097065a19c459f817507be08e400880b901c60bec1118b368063020404b832d01723e0408980e3060200c416780e509a6004411189d9166e31fc61440e581ca0b140a382d90c0d051e05c8031022603941968081002204ac0d480e306023e040a381a1170a2c1c0d58b8283430cb4008811301c602047c080b90ee61cc4288824f0455051e4ef89d51346143425540e58062044c071830101023e0405c832d028e277409690fb0d521c6430540318226038c18080970172020419680e5167a00c42698c3104460042072c0e30602025c05c832d03523fd40d88461097e004416286470c96173c30c824704460b3c095873113b230cc07285b1170e44b456b40bf9d820b9c11840818342025c2f880ab010202fc05c8c3f059e03940a141a1812e17c404081f11f0e0bfc1968671002202e419380bf0c1630bc38b852b0e6204ac3b08b8d1f2630cc26982d9029902fe2f881690491020604b80bf12fa17c40558183010102fe089825101c60c0404b832d0be2060c12c8467017e30fc12d8163002202e42ce85dd04461cc461981a1171902fe2f8825908ce0c0419685110ce2058c00880b90b3a177419382230ee630c405f81a1834238ca12cc097030617c4180832d04b219c402d80110172088c6184259812e0c04196805b002202e41118c3284a3044c04b85f115b619c456e8249840a016c24380fa822705d404bc0b9065a044c20a802d0be2004404b873083c317c4016414382ea038a07dc1e101c6360c0d48177081e047c07d8bfb16e62fd45f889c5060e0ee404e86bf0dbe060c05b8ac71ac60ffc12c843b0a76099c1758d6902860a5207dcd83023e103c28b8005024a192c05c80fb016e0b3c6b0423989a639bc002422b967e06a40a3422382560b3c155421b89ea14f210cc95f069628ea093c1270e59078610f82e503c1026e1a58a7301362b7a103c4251ad104e609c8e2c83c708e40b841a98cb617dc0d4807a8007000c1a6821082af0d1407840fb85523b62058cde520ee02240bd40818ce2277a02ec175000a00c4071832901720b3c1fc80c1065a119c02d84190ce230ca018cff50a2a0fe40028f8d01720cac11080e30bea039c2d485ad0b563b1c018805d0c161c5c37286fb06560b3c09587310582268c5c282eb209d017611085f50b5616a419585db09ee18dc17982f50206017404881570d521c64123860a806314541968221210e3fd47c680b906563e1c139802300620b3c19a87170dca40a405d81710d0e04bc07f836d01620d5c20b849301020a5c0d9408189320762011c47d06c5001607185170146063c6c180fb0442008c0c1800508c23e1c13981ad0bea0ad4008840f023e16ac34b8564800b008c05c832b1b060b3c040800504a207cc314850f15a5020655680811705001605c80050112183c61b802704921cc2002c61d0c5e00142f7850f1851008e05185170046049456340238172028c6c18b7304ee0cac0f186f3087e1874044860f17f6086c0118bf081f7028c07180fb164e17c41de848717f62b1c5f9811d17e103ee0c78d830a2e038c1038125160e264c07d8a9c840f17c4102c48708cd038e11580e314de05dc52b8965040a29b412d8d83147229a439880b8840b) (q (ReplayFast.packedGroup 6 0x6944f589c7061e00044db822313c619c405584d300b617c433f81c713c201b4115802f0c8a192406d860f1e6203ca08bc0010cfe007c4f041158ce227aa070c24312ce095c0aa89b681bb0af484240ad826235d202ec1fb12c100b616789b8805700b402e85f700f60b142ce854b0be2421c036801106120004015861d015a083c32980bd097e136404780dd00ea038406b85cf038a40ca070c137022a104c19a87190e361c9c358901b0339037604181db06ba1642056c2c50b3a01b42f8864b01ba01e4115802f015e183c785402b805a0b142ce806d0be20044000802b0c8a192c05680dd811e42ac1e281170a0e073411f40ad80f208ac69f802f87f63262015c02d00ba17dc03d82c50b3a152c2ab85f1210e01b40088309041e02f409b80ad031a03843218615005603c46fd83fb20e608ac17a8f3b1e6a36bc0178f2c815b194c79c8ef91e921364109858500be162c2098791066a1c847f987170d8209dc3b0812b0e6214ac7c982e8805b01740008173051200040b981490be20cb406e802d015a1ae435e86fb0eba089c19982d50675035e06b82c4822b0d4408a816b0256380c0b78e8c818b087c14680c504063d4210fcf591ed607ac7b1421d89ae194a108c24904b204b20fac2b1098219620f9cd1d1e5a07cc79a41b78c0202aa0d3c1a71ea634941068f4a834f069c00281f31eb9069e69581e91a6505660d38f16829704ac0a540c194f6030462641279cca04c4750410999c207e466d40f58bb20d9416586390ada15fa079c0f301ea080c10c8d3c81eb34c40da8f6281e735047b5820d1ecd03161468f5a81272a340838029974a04245224007818a097a001c003043e15e40dc82e50afa056428e807904b234e469b80f30052197404e834b051e03d45224003843e15e40dc82e50afa0dbc00181b7000e350467e8d43051e197429c853b0cca34ec0938ba4800f000c29d8006801319745224007800606dc1b480090372164c0ac8fc308ce1474003826d069633141018cc0800f024c00341b780f21472016c265020e00b200fc0db0456007a0a4c14902f5052e11580790295052600081f50291068e79e8f2b03d63cca0a4c063029201bc10883b104e206dc0d180c3063e0b5429587010d16097408686eb043906de0a4806f0422097c0db83b10656068c06190290dd21bfc16a831e851b099c0f48f66851300b410842699e3217e478d424b87ea12720fac5f100c503a619280e8834f343c0f98f12831308340f48d08830b0a6c14a81eb04ce3c5a044c5c7011105ae18b8437030903be04784648143023419a830305b9023e231805d0352118c22f800103ea02842d1824b08620ae41488317030a019c170831b011e027c82c83d304d206240b587410e920a3414486fb0d561b8c077864d00ea0b9c0ec81a7057e0d4215cc45f08c607d4050824b00220bbc17b873105710bbe06e801100020c242f884131fde1c64393819d0e62046482c82ee833b06741ad905905710286138832d03ea168c12584630002117c2fb8173016e02841098da283eb153c0fa421384de0f5438a879683eb0c1c17f821303e90bfe13682fe86130fdc1a882cd05c10c1e23186c48497010418341b782e6052412581b6860f118c2f88247017a0bfe309860f210e0b140cc820f0c8a07641dd857e83df16940f742859836296c142830f084e3f32003c34b000d0bd617a82ff1c2e07dc70942ff8356080c70742f59c2a38440fc8e1885e70bcc7058e1103d63862179c2f31c12099c70942f383d2080c70642ed85ae37346e081e91b750b5e16b8db903d636fa16bc20304ce36da0eac49f0cbe0b5c0ea42eb808e100c80842e394be094c51240b981b602e2121c175000101ae0ec824300d50b7e21b8435015506f6308901881c73da405786051e3a06f47808f5d1ed2160407180290abe0b8c3c890b681c7185c1e2857d05be038a171c72106e217dc2d283c50c2e1c44110907f00c60b7e809853c859717642bd8664858f18143008dd2858719c44b942b39cc238a42588e5a855b35dc6e084b11b990aae7748edd03d23b5a154cda11ae212c46ce429b9e2a3c640f48f20852b3c4c1018f1084ff0e0c2c6427b8706429a13cc38306f109de1c1900684df0e0c29f400587420012135c3a30009099e1cf800484b311240024251887a0012124c455000909161ce800484730e6c0024231874e0012115c4c9000908661cb8004841b0e540024203872600120fec391000907e61c7800483ef0e3400241f3871600120f5c389000907a61c3800483c30e1400241b5875600120d8c3a9000906ae1d2800482f3160c0bc411788be045a049c593012504161da8104834315c4106418b83d201720aecd8300b9055616781f282a70054159415180223fe407340a38022028c07341478156268433889b082870e640024127899a0012089c51509f5043e2c78a5e80f301e4002410d885a0012080c127043103ee15286d0805700ac1e7800481cb111c00240e38bee018a039c073212e091206dc373000900b6016806f06ea0cac0f08224805b036c01680dd8bee01ea06dc06f01b6089408c80c31bd60bdc6868fbe81b7062c2f88154819b11dc86c40c5820e042455940b984f602e46c081f91b8502e60fb81fd1dbd02be1e680db000902a611f908081070f240418004814b) (ReplayFast.packedGroup 6 0x41616d8105000604ac740822b05b2067c3248e830e62084a082c305177e43241bb40a98abe04da047c5730049016603382b500b21684002805b000a000c03380af008602a43c481cd0ca501660338003000a0ad42d08142808f05dc0aa403188ce00160b5808f0bfa0234002807502d6023c2f882b50c2a421c03781d303b10016050861502d6023c2fe8059011a00140828d2d1a1e05cc0b5808f0bee01bc69d81d30b0233ec2af8031016e0422018c06f03a633ec6968d3b0b0217dc0c68127191a16e4023837b1ca20bc47bc8579006234fc78581f902ca0042093cd3b03a633ec2af8d0f021304241f18fcb0f26162a082c173011e046202cc08f0be200ba002c08f06fa023c81e816b000a074c02c81d8800b04140478173000a04661158010800b023c0468005207a34ec693855d033634ec68285830bee06bc6684109998e331410182b5198103de093813f0271019e04780030b3e06940e0805b02ae03dc033806d03de07340e340f7a1560dfc07840ed864e182a05ec55f017a3ff2056c425040e02b466240dd832602f67e8827e8127012c21880838006063a025c0a102e6089c04182df0862012c6348a830606016c62e801104462f7a025c173044e020c16f804a8107020c0b98226810704b4070844301d9012e227867113e900a606880290ce20aba001c64b02ea0ad43238003011a05d40d180830096061c04980dd0179024e041809301bb04cc10680a101b9024e04982191d1d012e0ba87b3011a0784001c175030e0874046804b03720dbc37083db02120284001404b82ea03dc02581a90c8e05d40c3849f0232175c0de81de823305d43238187093e076c025808d0c8e186411d90868097012c0ba80f780862d0a025c647009603dc10e808d02ea061c0fe81f681ef03dc3238175030e127c84881da809705d40c3849f02ce028407b8119030e012c6568edb09f503de10e808d0c8e05d40c3849f0362028411c8789056203dc0f14239809604bc0fb41e383b6078c0ef41b1830e06c40fec0a1023d06c60468175043a191c08481b1030e05cc05082af0022147416782d103fa2da210ec175056907863238082812708e40f08e9a805300a4140810b0125086612480bc83fb036c03c8251011a34aa0fcccdf19c2080c66d41f783ee04220d8c26703f23ccc0d88f3683f308640fe8f3c83ef07dc2e28131027a07f474541f78212099c2e2813319e607e46764109821207dc72f81fd1cc507de08481f70362396a106c20d04390596147816484d713c40b842679a3634640fc8d1e8347068c13381e104723cda133cf2f03f23ca20dfc609037d083610681f90472394a106ce5f03c23962084c10919b907de10c81f919b9006e115801a826b04d409d8e4a805707dc133820d0055099e68582031a21097624d8664843b0874731424983f23a52122c12d069602aa0fbcf211a1e086478b41e9849a09cc0c240d783d207da002c0d71e2a3c840028d1084873a6474981eb1d41087672d81eb1ca9069e1b781b906d23eb405741438286087208ac1a7022a069c1218d2703c234b2121c1a703fa09147a64231849239920f4c2311e8207a4797423186e207ac12141f79e6e3ca41338f3482f3158c0bc41ab8bf202aa0a1c143035608ba0a1c23103ee050c7a7423184623d5212cce5d1cae07ac7324249849207a41338e5e849339641018e5284873cb41018f28847f3a640998e5c82f317e40bc421f880e2d54127821e846307a47af422f843a080c1338f4a844f089c070812d08862ffa113c227015610d44e44227889e10dc608422581ca055210fcc19004204b210ec21d1ea63d340fc8f56843b08747ae81eb1ed108760f082391ec1000610e800083df07bc000408981120002089c1130001073e0e780008437321c00042118bc20002051c0a30001083e10d800080b7016c0004111822200020fdc3e90001071e21480008383123c00041b587da00020c7c18f0001014e0298000834b3fd4000419d991200020c6c7c70001060e0c180008313404c000418789a600020bdc4d1000105de289800082eb135c000417382ee00020b5c4610001056622e800082ab14f400041498a72000208cc5370001043628c800081df145c00040e58a2a000206bc0d71e2609ac68740d7836a099c68440bd9d223a5c0f58e9e814b396474a81351ead02860ba8000811b14ec000407b84220394070406f87960292024c03b0091018e7e28fc3014901060ac804103123c42020c15903120014685401b81b63a62000c001003601040314067811e424a015c1b51e31006e037817b003602841ba401b80c616842fb807b005606a42f882c50c66039c03680d7017a019c00d818706ca01e401784090c2a020a033c0bd00c617dc03d80670826023439887190e4e067206bc0630b4209b42e881c1033238cc07740a18612018c0d482e1064e17c41628225075a046407380c3014208bc38b82f71f6a09b40e0810d01ae03ba09bc75b1fa242da077c0ef08d1045e2ba86f8812b0254127825b16c5039607282110155045611881f70286348a070c00102ee271c0008117015603844bf81830229038608b80ab01c226940ae8114822f000408b8177138d045e022800102ea259c18089b7022e088c4f14117936e00040ba89670be2265409581170ed61c1416a89a50c76))) (q (q (ReplayFast.packedGroup 6 0x754020401f80b2007c2ef801b01560114050867112e627f405e89c28077039401a80258076012a00fc01f0bbe006c1a4863701c6011200fc059036a177c001801b0156007c06e80d70b3a00340128163008a172c33880e313863f5406281d10806029c16781f281c7016419680ab0ce2051c04a8731138503760da82b481af06d4025401f8006089200dc173136601140958003036a003405380a1056a27244b1801b01b6007c3d98f351a5a1d8c166813d0d522684132815d13a503461428c0080cb000c031405f80be0192065c587045d03160cb81f480ab000c02a40bd8602088a05ac17b06c1012e001804a814f05cc08c40a582ee03d204dc05918b901f602c8bde80e305dc25040678006194a029c0030d290146001814c809f029415683e7077d01366b08d59027635a201cc003002e194a00cc07d00e201ba003cd5f0bd60aa2000c69d00a6084410d8321016e03bc0c58043023e196c00381010352024c000810b1cce39841e180191cca151430282448033073487a40018d3a08440d480930316047c10d83210136000428e83c31cc1001e08f8dd11b7235a42b38039090a0abc28e800704f609543948da10f5e0714236828f1b09002e084869d00a6084410d8321016e131400082ad00161834154400b8032181460c4001816216bc10d83210d3a014c04d80010156260c07089cb001625ac16480be8087128408884771bcd001608181cf041e001469d8d3f051e010c025835f075e34b42c080471a7a39c40ce82a280970034329404783fe17e405e40439a7e15a414783dd080234f478581ff032a1b2436587a30f5e16fc2a38624806712741b3402b81de049477680b0804f03dc679401785b6000c0c780e7001a07ec086805b036a019c0b8909705b2047c014804b056500360018649056a00340578143008e000c11281b8801b0b6c08c8017001a0ad43248027000601bc0a4817100620fd427d80ff02c60d941ab40278142000c15a8649002e01bc175800d05b200c4013823d08020b6416d864501620c946538162804f000c018806f07ea00ac11a8026805711f40894027800601bc175806b1efa3e6c0264017856a192464c9039008600d2006c00d07f60ad4324800300de00c400b82d9009d005e32482b5001a0014145800300de005c83f9080802f00340188003056a192403783f50802054400180f3000a05bc053800301e601bc0028d3b0bf2038a006c0030c920ad4002801702e60b640378031080203cc20180e5005609cc0e1800c802f001415a86490392073416d8467000a000c0198975016a100c028824d002e009a015c02b1c0e06da00bcf210bf23c8a006c1f1000a000c03783dd08020fd420185df20fe03cc27d84790146003400b85f9015601e407140179c3234ec7b68ee91b9a01e42b08016816b100435140a780f206ac07b408d8b6e095c05f40659fe61c842c28064810f157c06e408587c63f441f94065a14a04ac13c40618af207b4012404f8496085201fc4450e3e02c401dc3f50af213ec24d800c806b04540468033814600d41158259022a00cc0b9822b00de028401a80050f66090c09980d705b2191425382af0a3a096c0684035883a01ba019c115022e049c0378173002204dc0e2822b00de421403290a9039a035c01d80350066021c10481eb1dfd00d674c81eb1d2500ce390879100de073406b90a900764214009803f000a00cc16b80b5018a156401a858120ad00d6037908500ca3d340bc8efe80671b5c037908500c20bcc032804f010a00cc7a68eff006a05fc09480a68067021436a869f0da63f2c0f580db1daa157c019819103e2032c11081e8807701bc842806105e6019402782ab1ec23d5c7508f0502fa15ac01d87650da61b5c7d98fcb1f46064c0f88281024211ec1ac83dd053e04a41768085014d04de0b98011024e01bc08b822b039a035c09c87b3026d04e6037823102661ecc7504137826e07ac11f41379d2604cc72b4127811a045208bc115011a061202ec34b00b9045600181428213004402980e681c708ac69680db02c231a424d8f0a819f000c0aa40c7878e0452060cd671bba0354721407b82e60304001807b0b4a03c403d8067025a030402d81090b4a000c07080a3098a031c07181ef212e033a071c3b3022e038c2ff81be818f000c02d85a5018e0ecc0e68694818f01b40f7407b80b2000c0708079018204b403d805b0146042411582b51a6637ec5a181b9210a04bc0a182b31d3a19043248133040103060028467000a05cc051812d014203043388bff0a5616945da812b14b20c3c046806d018e042409382a116e9049e2d28511176a0b342558233065601d4594806f06be058a060cc0917b20c9c002812d01c2096c53d830101460b3c20d812b01821c5c38d86fb0d62052c2d285c905422e62084cc010ce23132047c08f0c021814753408f9d0a17e474140498256000c678822b0212169467986050bf2339c67a8f7519ca160c2d4800319e2009404785750aee33dc675804919c50426095800319e208ac08482cf19d21914095800319e208ac2628109059e33a400283270b4a33cc093812b05b209bc0cf87950f920f8405082331515049e2d28cf719d233cc002815905b209bc0cf87950b921f2438183e10d6a196c32e814519ea040c151835f022104262d2821319e5) (ReplayFast.packedGroup 6 0x3a2a002c04d07ce38ba000c06d004200142f981630b4a00340018001047a05c4343836b001e07bc037814906be1a5a007c23d02e2098c0508163004216940b9836d06aa073407e808b00ce42243168324800300840028163000601fc00685570b4a003c0b886d9002e00047408f211e2e3bcc2c08058802f000c037806b06be1642000c0210b4a0034000805b002e014a000c00d000a05c4278802102c6000c03f82d302920eec27d8477004618b40004023800a058c00680a10042000c03f8cad0116404412086d90b4a05cc0118029033238f47328d691c6e160c3028084801f00340508093000605bc34380b3081a038c06e814906da03fc27d40058062016c0bb80210b4a00340b98003014602840d680d7210e01ec2d685a91d8e11dc00283bb1bf60db4066803d08460a8402180e91bce19140f8804f0b02003c15d81c5006a026405480c91dd639d475a81791da900d606c8260801f05cc001803b0c0a02743928072800b00c40bb80d71d8e003405080210b4a02d400290110b720332002c0210b4a00c4001806f00c2019c07a80d70b56003405a803302ee3b1c2d681ad00f6421c0508173006a05bc056809d0132027c07c8005052e11f4105800f00770204084400580de001407b803b015216042c18efe807739d40988e36806b00842d28031000601bc030806701ea035c2d5800d016a00cc2d4908701ba070c00280351c2238646f88e1b1bbe354c70e8581051e011a01ac0bf1b2637342c18034800b33ec66f8005198900d603b80bf1ba235a46c280d9051e021a018c02f01ae16ac0a484fb085e18ac1ab402f8042169400180cf078a185c07a8188804300340498173000600c415a802f0106016c0d380c7019601ec03a80a7042e3d4c010810a801b06d415a800301ca0554006802f856a058c2ce804b030200d2006c02f01aa00ec32080a3036a08ac03c803f056a00340b980031a5a347478580db01d6304a01fc0e50f6e00fc3178089053900fe00180e5036a055401f80af036a0ad40b9800301ca055401f80350bbe031206ccdcf0bf23732040c0450201017e06c87370101016685b805f0f21002e02c800a80230164082801081830304008410b8022016410f402980b200a2049c059012503460688010821301641718010820701646be410180b2043c008407980f2004207cc34b00210206040801081eb016483f409580b20252079c059067103b602c824c81cf1abc00840e383ce0042070c33f0021037e149801081bb381c00840d99f9a004206bc0590be9035602c906881a7035400840c38186004204fc09f0021027604e80108133026400840bf81a6004205ec0df002101de03b80108173036400840b780b20c12055c0591645029602c8bee812f01645df409180b23062046c059151501ce02c819e80bb016454c405780b209ca022c25b0021010612780108057094c008402580b204b200fc059184d006e00885110aa20eda008c01b0142004200dc183003d004602c81730022258c00d80e10156274c2d9802b139600940ee89a0804b0164015801102e626cc01289910656258c4e9830f0036038405585b30caa007c8438059008a00444e584711322006c070850f029e089c4e485f520d2176c1e9852b09e6025c2d582750e2608a427b81491e0500ae0b98011004a26444b180450036016c01589a1054e00c2015c01113660cac00d80e10a1e1dca012c0590036038405581730022274c2d98963003e0114001816303ca27242ce8025012200ac07c80730632268402089cb02ee016c1a4803106be010c03740418caa143c0a7822d04f900ae131801e804b0164022817300222724295801b01c20f4c113830f015616cc32a850f029e000c14184590e9211bc23886c31396057c1a48103039d007e0b9801112f602844b180590022006c07080ab023a2722008c059065a007c0778003010605740088e6f0c5e133c012824d040a1694015802d808601b40374025803600b400f80111cde0094070850f0f821aa438c82d116be0bec0b085af099e03b405f8978805b016400f8011008a39bc01284cf0156097c12b873112c1004602c801b003e057400889a905a2038405589bb064e00b44c18287014225aa016c183003d009602c801f099e057400d80e10156257c4bb811d134d004602c847b003e006c07080ab02d205740c18f8f023e00440168969011a2602008c32d0006004400d80b701c211c4262852b1922324c6b484f300ba04043828f1e803f01640558671003e02844b9401f80b20cb44e1804502560b3c193801f13fa006c07080ab0602143c143898b0956051c31b8319004a1e140ad402580b20c9c35c86a90df61c64160833504ea3fb404a401f80b202ac00f8671138602f4022401f8142016416180aa803706d400f800300360cb401282b5015e00d4020859d02c5009607280cf004a0d94125805700b2000c00d801f065a058c006824d04e606ca02bc05907ea0094022849b0006100c200836500360cb400f805701560df402586710396058c4fa898b04e602e202bc0e5031e015c20083f504b9015e05780a5056a058c0204025804a02bc0d08057009502be1be80350b3a058c0174025856a006c1968003003e031407280af004a01ba062c2b50189010602c824d04e60102062c0590b3a00340b1824d04e6)) (q (ReplayFast.packedGroup 5 0x142f9809302e6047c0008687025e10bc1b580b309f603bc014816f02920302000c0050022191401085a50072028c000800d098a05cc16c811f02c6024c001806d02e202ec035800b00ea0eec03d802901a215fc0048045066216bc046805f0135004600280210b4a0034001806700a2075c0ab86d902e2001e00285f3001a001a004c0050be6003400180a30aca001e343842f02921cca002c0210b4a001403382d9002200842d280051a2a0284033800d02e61a1c09780d7016603542d682f901620c9400381cd0a61001e0b980050042169400880d50162028406b85ad1a2a0be419281f1001a01ec0b78067014604bc34380b3056e42447ef8001000600240e18017000e006400d809d020e32f41638072803702c401d84091a2617e402e401999ae332c0698cb4800f04fc00380bf017a3762003cd450172001a00bc0e7007602746aa80b9198d002600b8009027e35ac05f8de0801302c46708cc71a8233f46a1828f013a002200bc0170032006c0548099006e32d200dc5810b06340a00cc0b1197233fc04e85f91a02017200bc13f00ee005c0548dd7017e356a00bc5810b0638ea008c0210b4a0014033800102e6000c051803905b2004402b81bb038607340f880170256012409f80770036028400c401b804e0cdc70f85830151006601085a5001a000c0a9811f070201bc135849c802f005c006800502e6004402b819d00f6091c01085a500ce0b6416480a300322dc45f08bc1164a14ac17e871d018605b42f44019802e003400281730022015c0ce807b0042169400180a30ce22edc58b852b0186006c0508a46802f003400281730022015c0ce807b048e024c00b80b7014a02ac03e809d0186038200bc0210b4a001403382d900e600440e682470146000400684c502e6000c09587310426024403680d7004e02d407a85ab006601ba008c021000a169403382d902e60044076819d002e01cc00c801d0046084c00f8ea90cba03547534023801a00140b980ed033a01ec04a832f0a1a0284255803a803b02ac02080968033003403d800102e6028c257812b014205c405b807d0cf202ec06f401781460114015801902562c5a008c00d004200142d280670002024c0518011003212c4036801680330354047401781aa09a2008c01100490016010800501ae3f7c2d2800302de005c0a4802e802f16ac7638697092200640664005800a18bc322815d000205cc0c1816900ae03b408f801c800b000401085a5001a000c03d8103014201b40b886450516366480880050c6e00c2002c0a301e6046c030804f000a12c409a4005800a3a240a08e26800b00140a080690b02) (ReplayFast.packedGroup 3 0xc01085a5000a058c2f980010afa015400482a5000e04340bb800b0246018a003c0210b4a00142f9800100aa002400380a101f500260028163000200842be857b022200240038005004216940018163000215f40a480f08017001400080210b4a17cc0e48054800f001401085a502c600042be85f300aa003427d840d0026001a004c0210b4a00142f9800100aa058c2be8357002a001e0e48064800302840008021000a08f411b800900da05c4003800f03dd00260b18003069201441af8071094e033414c8152800300140b180210b4a000c008864505b200040bb835f00590006006801105b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25573 : (runProg 6 (evenMask 217) (s25573,get4 s25573 0) p25573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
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
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [12] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 34] [12] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h12 h60 h64 h72 h76 h79 h80 h84 h103 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u93 (R u79 Z1595 79) 93) 127)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u123 := (R (R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127) u128 128)
  have u119 := (R (R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127) u128 128)
  have u115 := (R u123 (R u119 (R u113 Z2612 113) 119) 123)
  have u55 := (R u119 Z2787 119)
  have u59 := (R u123 Z2999 123)
  have u121 := (R u127 (R u124 (R u123 Z3026 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3031 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3032 123) 124) 127)
  have good : Claims4 f s25573 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4031 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1116,(R (R Z4890 u72 72) u107 107),Z1116,Z1116⟩,⟨Z1962,Z5718,Z1962,Z1962⟩,⟨(R u64 Z2855 64),Z7113,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4431,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1307,(R Z5167 u103 103),Z1307,Z1307⟩,⟨Z2151,Z6077,Z2151,Z2151⟩,⟨Z3319,Z7336,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z452 65),Z4583,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1503 29),Z5504,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2331 45),Z6803,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3577,Z7605,Z3577,Z3577⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4805 u72 72) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1817 u103 103) u107 107) u115 115),Z5606,(R (R (R Z1817 u103 103) u107 107) u115 115),(R (R (R Z1817 u103 103) u107 107) u115 115)⟩,⟨(R u49 Z2578 49),Z6950,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4146,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1148,Z5100,Z1148,Z1148⟩,⟨Z1990,(R Z5741 u107 107),Z1990,Z1990⟩,⟨Z2965,Z7175,Z2965,Z2965⟩⟩,⟨⟨Z267,(R Z4475 u91 91),Z267,Z267⟩,⟨Z1344,(R Z5425 u107 107),Z1344,Z1344⟩,⟨Z2183,Z6405,Z2183,Z2183⟩,⟨Z3392,Z7377,Z3392,Z3392⟩⟩,⟨⟨(R Z509 u76 76),(R Z4632 u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1535 93),(R Z5527 u91 91),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2363 109),Z6834,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3619,Z7667,Z3619,Z3619⟩⟩,⟨⟨Z927,(R Z4827 u72 72),Z927,Z927⟩,⟨Z1833,Z5633,Z1833,Z1833⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6975,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4170,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u119 Z1190 119),Z5122,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z2039,(R (R Z5790 u103 103) u107 107),Z2039,Z2039⟩,⟨(R u124 (R u123 Z3080 123) 124),Z7229,(R u124 (R u123 Z3080 123) 124),(R u124 (R u123 Z3080 123) 124)⟩⟩,⟨⟨Z307,Z4514,Z307,Z307⟩,⟨(R Z1383 u59 59),(R Z5449 u91 91),(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨Z2243,Z6722,Z2243,Z2243⟩,⟨Z3456,Z7506,Z3456,Z3456⟩⟩,⟨⟨(R u12 Z581 12),(R Z4679 u107 107),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5553 u107 107),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2492 49),Z6869,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3671,Z7712,Z3671,Z3671⟩⟩,⟨⟨(R u84 Z1025 84),(R (R Z4845 u72 72) u91 91),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1862,(R Z5661 u91 91),Z1862,Z1862⟩,⟨Z2762,Z7003,Z2762,Z2762⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4347 u107 107),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1226 u20 20),Z5146,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2070,(R (R Z5824 u103 103) u107 107),Z2070,Z2070⟩,⟨(R u64 Z3171 64),Z7265,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z366,Z4547,Z366,Z366⟩,⟨(R u29 Z1470 29),(R Z5475 u107 107),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2300 45),Z6758,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3533,Z7539,Z3533,Z3533⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4756 u72 72) u91 91),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1753,Z5579,Z1753,Z1753⟩,⟨(R u49 Z2527 49),Z6906,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3716,Z7776,Z3716,Z3716⟩⟩,⟨⟨Z1042,(R (R Z4868 u72 72) u103 103),Z1042,Z1042⟩,⟨Z1931,(R (R Z5685 u91 91) u103 103),Z1931,Z1931⟩,⟨Z2781,Z7047,Z2781,Z2781⟩,(R Z4007 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4036 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1121,(R Z4899 u72 72),Z1121,Z1121⟩,⟨Z1967,Z5723,Z1967,Z1967⟩,⟨(R u64 Z2860 64),Z7128,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u65 Z221 65),Z4442,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1316,Z5173,Z1316,Z1316⟩,⟨Z2158,Z6115,Z2158,Z2158⟩,⟨Z3333,Z7343,Z3333,Z3333⟩⟩,⟨⟨(R u12 Z472 12),Z4595,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1507 29),Z5512,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2335 45),Z6819,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3589,Z7636,Z3589,Z3589⟩⟩,⟨⟨Z883,(R Z4809 u72 72),Z883,Z883⟩,⟨Z1821,Z5612,Z1821,Z1821⟩,⟨(R Z2649 u60 60),Z6954,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4152,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1160,Z5106,Z1160,Z1160⟩,⟨(R Z2000 u55 55),Z5754,(R Z2000 u55 55),(R Z2000 u55 55)⟩,⟨(R Z2970 u60 60),Z7180,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z290,(R Z4487 u91 91),Z290,Z290⟩,⟨Z1353,(R Z5431 u91 91),Z1353,Z1353⟩,⟨Z2187,Z6497,Z2187,Z2187⟩,⟨Z3397,Z7385,Z3397,Z3397⟩⟩,⟨⟨(R u12 Z516 12),(R Z4644 u103 103),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1555 29),Z5533,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2384 45),Z6842,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3637,Z7688,Z3637,Z3637⟩⟩,⟨⟨Z953,(R Z4831 u72 72),Z953,Z953⟩,⟨Z1837,(R Z5639 u107 107),Z1837,Z1837⟩,⟨(R u119 (R u113 Z2708 113) 119),Z6982,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4174,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1203,(R Z5128 u91 91),Z1203,Z1203⟩,⟨Z2043,(R Z5796 u107 107),Z2043,Z2043⟩,⟨(R u124 (R u123 Z3087 123) 124),Z7235,(R u124 (R u123 Z3087 123) 124),(R u124 (R u123 Z3087 123) 124)⟩⟩,⟨⟨(R Z322 u15 15),(R Z4523 u103 103),(R Z322 u15 15),(R Z322 u15 15)⟩,⟨Z1413,(R Z5456 u103 103),Z1413,Z1413⟩,⟨(R u12 Z2251 12),Z6726,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3491,Z7513,Z3491,Z3491⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4688 u107 107),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5560 u103 103) u107 107),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2505 49),Z6887,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3679,Z7720,Z3679,Z3679⟩⟩,⟨⟨(R u84 Z1029 84),(R (R Z4851 u72 72) u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1867,(R (R Z5666 u91 91) u107 107),Z1867,Z1867⟩,⟨Z2769,Z7011,Z2769,Z2769⟩,Z3889⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4354,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1234 84),(R Z5151 u107 107),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5833 u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R (R Z3207 u125 125) u128 128),Z7278,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4559 u103 103),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1475 29),(R Z5481 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2304 45),Z6768,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3539,Z7546,Z3539,Z3539⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4760 u72 72) u103 103),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1760,(R (R Z5590 u91 91) u103 103),Z1760,Z1760⟩,⟨(R u49 Z2531 49),Z6910,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3722,Z7797,Z3722,Z3722⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4872 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1945,(R (R Z5696 u91 91) u107 107),Z1945,Z1945⟩,⟨Z2785,Z7084,Z2785,Z2785⟩,(R Z4014 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4130,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1135,Z5091,Z1135,Z1135⟩,⟨Z1972,(R Z5728 u103 103),Z1972,Z1972⟩,⟨(R u119 Z2870 119),Z7138,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z247,Z4451,Z247,Z247⟩,⟨Z1328,(R Z5179 u107 107),Z1328,Z1328⟩,⟨Z2170,Z6205,Z2170,Z2170⟩,⟨Z3341,Z7354,Z3341,Z3341⟩⟩,⟨⟨Z492,Z4603,Z492,Z492⟩,⟨(R u93 Z1527 93),Z5516,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2339 45),Z6823,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3595,Z7643,Z3595,Z3595⟩⟩,⟨⟨(R Z906 u20 20),(R Z4815 u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1825,Z5618,Z1825,Z1825⟩,⟨(R (R Z2653 u20 20) u60 60),Z6962,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4160 u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1172 u55 55),Z5111,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z2030,Z5770,Z2030,Z2030⟩,⟨(R u124 Z2985 124),Z7203,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4495 u91 91),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1357,(R Z5435 u103 103),Z1357,Z1357⟩,⟨Z2198,Z6579,Z2198,Z2198⟩,⟨Z3434,Z7492,Z3434,Z3434⟩⟩,⟨⟨(R u12 Z567 12),Z4656,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u64 Z1621 64),Z5537,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u64 Z2452 64),Z6851,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3644,Z7692,Z3644,Z3644⟩⟩,⟨⟨(R Z960 u20 20),(R Z4836 u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1847,Z5648,Z1847,Z1847⟩,⟨Z2744,Z6986,Z2744,Z2744⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4183,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1210,(R Z5133 u91 91),Z1210,Z1210⟩,⟨Z2047,(R Z5803 u107 107),Z2047,Z2047⟩,⟨(R u124 Z3098 124),Z7243,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4531 u107 107),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u12 Z1425 12),Z5462,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2279,Z6741,Z2279,Z2279⟩,⟨Z3498,Z7522,Z3498,Z3498⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4702,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1733,(R Z5566 u107 107),Z1733,Z1733⟩,⟨(R u113 Z2516 113),Z6893,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3686,Z7736,Z3686,Z3686⟩⟩,⟨⟨(R u84 Z1034 84),(R Z4855 u72 72),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1871,(R (R Z5672 u91 91) u103 103),Z1871,Z1871⟩,⟨Z2773,Z7019,Z2773,Z2773⟩,(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4399 u107 107),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1245 84),(R Z5157 u103 103),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u45 Z2084 45),Z5848,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z3279 64),Z7311,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z406,Z4564,Z406,Z406⟩,⟨(R u29 Z1483 29),(R Z5488 u107 107),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2310 45),Z6772,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3547,Z7567,Z3547,Z3547⟩⟩,⟨⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R Z4764 u72 72),(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111)⟩,⟨Z1765,(R Z5596 u91 91),Z1765,Z1765⟩,⟨(R u113 Z2551 113),Z6920,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3737⟩,⟨⟨Z1095,(R (R Z4878 u72 72) u103 103),Z1095,Z1095⟩,⟨Z1949,Z5708,Z1949,Z1949⟩,⟨(R u127 (R u119 Z2822 119) 127),Z7088,(R u127 (R u119 Z2822 119) 127),(R u127 (R u119 Z2822 119) 127)⟩,(R (R Z4019 u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4139,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1144,Z5095,Z1144,Z1144⟩,⟨Z1976,Z5734,Z1976,Z1976⟩,⟨(R Z2892 u128 128),Z7152,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z260,Z4462,Z260,Z260⟩,⟨Z1336,Z5188,Z1336,Z1336⟩,⟨Z2178,Z6369,Z2178,Z2178⟩,⟨Z3366,Z7363,Z3366,Z3366⟩⟩,⟨⟨Z505,Z4615,Z505,Z505⟩,⟨(R u93 Z1531 93),(R Z5522 u91 91),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),Z6830,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3615,Z7654,Z3615,Z3615⟩⟩,⟨⟨(R u84 Z922 84),(R Z4821 u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1829,Z5623,Z1829,Z1829⟩,⟨(R u84 Z2667 84),Z6971,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4166 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1180,Z5117,Z1180,Z1180⟩,⟨Z2035,(R Z5777 u107 107),Z2035,Z2035⟩,⟨Z2989,Z7209,Z2989,Z2989⟩⟩,⟨⟨(R Z299 u72 72),(R Z4500 u91 91),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1368,Z5441,Z1368,Z1368⟩,⟨(R Z2213 u59 59),Z6717,(R Z2213 u59 59),(R Z2213 u59 59)⟩,⟨Z3451,Z7502,Z3451,Z3451⟩⟩,⟨⟨(R u12 Z574 12),(R Z4674 u107 107),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u80 Z1646 80),(R Z5545 u107 107),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u80 Z2476 80),Z6860,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3652,Z7702,Z3652,Z3652⟩⟩,⟨⟨(R u84 Z1018 84),(R (R (R Z4841 u72 72) u91 91) u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1856,(R Z5656 u91 91),Z1856,Z1856⟩,⟨Z2753,Z6994,Z2753,Z2753⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4330,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1217,Z5139,Z1217,Z1217⟩,⟨Z2053,Z5812,Z2053,Z2053⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7251,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z359,Z4538,Z359,Z359⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5468,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6754,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3506,Z7531,Z3506,Z3506⟩⟩,⟨⟨(R Z693 u16 16),Z4715,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1737,(R Z5572 u107 107),Z1737,Z1737⟩,⟨(R u49 Z2523 49),Z6901,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3694,Z7749,Z3694,Z3694⟩⟩,⟨⟨(R u84 Z1038 84),(R Z4861 u72 72),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u109 Z1906 109),(R Z5678 u91 91),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2777,Z7041,Z2777,Z2777⟩,(R (R Z4002 u72 72) u91 91)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4422 u91 91),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u29 Z1261 29),Z5161,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R Z2133 u107 107) u121 121),Z5864,(R (R Z2133 u107 107) u121 121),(R (R Z2133 u107 107) u121 121)⟩,⟨(R u64 (R (R Z3286 u60 60) u63 63) 64),Z7320,(R u64 (R (R Z3286 u60 60) u63 63) 64),(R u64 (R (R Z3286 u60 60) u63 63) 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4572,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R Z5495 u107 107),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125)⟩,⟨(R u109 Z2322 109),Z6798,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3569,Z7585,Z3569,Z3569⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4801 u72 72) u91 91),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1789,Z5601,Z1789,Z1789⟩,⟨(R u113 Z2556 113),Z6946,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3756⟩,⟨⟨Z1108,(R Z4884 u72 72),Z1108,Z1108⟩,⟨Z1956,Z5712,Z1956,Z1956⟩,⟨(R u64 Z2851 64),Z7107,(R u64 Z2851 64),(R u64 Z2851 64)⟩,(R Z4024 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4032 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1117,(R (R Z4892 u72 72) u107 107),Z1117,Z1117⟩,⟨Z1963,(R Z5719 u107 107),Z1963,Z1963⟩,⟨(R u64 Z2857 64),Z7120,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z194,Z4434,Z194,Z194⟩,⟨Z1309,(R Z5168 u103 103),Z1309,Z1309⟩,⟨Z2154,Z6079,Z2154,Z2154⟩,⟨Z3320,Z7337,Z3320,Z3320⟩⟩,⟨⟨Z459,Z4584,Z459,Z459⟩,⟨(R u29 Z1504 29),(R Z5509 u91 91),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2332 45),Z6809,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3578,Z7607,Z3578,Z3578⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4806 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1818,Z5608,Z1818,Z1818⟩,⟨(R u49 Z2579 49),Z6951,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4147,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1149,Z5102,Z1149,Z1149⟩,⟨Z1995,Z5743,Z1995,Z1995⟩,⟨Z2966,Z7176,Z2966,Z2966⟩⟩,⟨⟨Z270,(R Z4479 u91 91),Z270,Z270⟩,⟨Z1345,Z5426,Z1345,Z1345⟩,⟨Z2184,Z6449,Z2184,Z2184⟩,⟨Z3393,Z7378,Z3393,Z3393⟩⟩,⟨⟨Z510,(R Z4635 u103 103),Z510,Z510⟩,⟨(R u93 Z1536 93),(R Z5528 u91 91),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2364 109),Z6839,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3620,Z7668,Z3620,Z3620⟩⟩,⟨⟨Z929,(R Z4828 u72 72),Z929,Z929⟩,⟨Z1834,Z5634,Z1834,Z1834⟩,⟨(R u84 Z2673 84),Z6976,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4171,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u119 Z1193 119),Z5123,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2040,(R Z5791 u103 103),Z2040,Z2040⟩,⟨(R u124 (R u123 Z3081 123) 124),Z7230,(R u124 (R u123 Z3081 123) 124),(R u124 (R u123 Z3081 123) 124)⟩⟩,⟨⟨Z310,Z4515,Z310,Z310⟩,⟨(R Z1384 u59 59),(R Z5450 u91 91),(R Z1384 u59 59),(R Z1384 u59 59)⟩,⟨Z2244,Z6723,Z2244,Z2244⟩,⟨Z3458,Z7507,Z3458,Z3458⟩⟩,⟨⟨(R u12 Z585 12),(R Z4680 u107 107),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5554,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2493 49),Z6871,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3672,Z7713,Z3672,Z3672⟩⟩,⟨⟨(R u84 Z1026 84),(R (R Z4847 u72 72) u91 91),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1863,(R Z5663 u91 91),Z1863,Z1863⟩,⟨Z2763,Z7004,Z2763,Z2763⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4350,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1228 84),Z5148,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2073,(R (R Z5826 u103 103) u107 107),Z2073,Z2073⟩,⟨Z3183,Z7266,Z3183,Z3183⟩⟩,⟨⟨Z369,Z4548,Z369,Z369⟩,⟨(R u29 Z1472 29),Z5476,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2301 45),Z6765,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3534,Z7540,Z3534,Z3534⟩⟩,⟨⟨(R u80 Z709 80),(R Z4757 u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1754,Z5582,Z1754,Z1754⟩,⟨(R u49 Z2528 49),Z6907,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3718,Z7777,Z3718,Z3718⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4869 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1936,(R Z5688 u91 91),Z1936,Z1936⟩,⟨Z2782,Z7054,Z2782,Z2782⟩,(R Z4010 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4042 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1122,Z5088,Z1122,Z1122⟩,⟨Z1968,(R Z5725 u103 103),Z1968,Z1968⟩,⟨(R Z2863 u55 55),Z7130,(R Z2863 u55 55),(R Z2863 u55 55)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4446 u107 107),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1321,Z5174,Z1321,Z1321⟩,⟨Z2159,Z6185,Z2159,Z2159⟩,⟨Z3335,Z7344,Z3335,Z3335⟩⟩,⟨⟨(R u12 Z475 12),Z4596,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1508 29),(R Z5513 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2336 45),Z6820,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3591,Z7637,Z3591,Z3591⟩⟩,⟨⟨Z900,(R Z4811 u72 72),Z900,Z900⟩,⟨Z1822,Z5613,Z1822,Z1822⟩,⟨(R (R Z2650 u20 20) u60 60),Z6956,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4154,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1165,(R Z5107 u103 103),Z1165,Z1165⟩,⟨(R Z2001 u55 55),Z5757,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R Z2972 u60 60),Z7181,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z291,(R Z4488 u91 91),Z291,Z291⟩,⟨Z1354,Z5432,Z1354,Z1354⟩,⟨Z2188,Z6501,Z2188,Z2188⟩,⟨Z3399,Z7489,Z3399,Z3399⟩⟩,⟨⟨(R u12 Z522 12),(R Z4651 u107 107),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1564 29),(R Z5534 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2393 45),Z6848,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3639,Z7689,Z3639,Z3639⟩⟩,⟨⟨Z954,(R (R Z4832 u72 72) u107 107),Z954,Z954⟩,⟨Z1838,(R Z5641 u107 107),Z1838,Z1838⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6983,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4175,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1204,(R Z5129 u91 91),Z1204,Z1204⟩,⟨Z2044,Z5798,Z2044,Z2044⟩,⟨(R u124 (R u123 Z3088 123) 124),Z7239,(R u124 (R u123 Z3088 123) 124),(R u124 (R u123 Z3088 123) 124)⟩⟩,⟨⟨(R Z326 u15 15),Z4526,(R Z326 u15 15),(R Z326 u15 15)⟩,⟨Z1414,(R Z5458 u107 107),Z1414,Z1414⟩,⟨(R u12 Z2255 12),Z6731,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3493,Z7514,Z3493,Z3493⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4694,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5561 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),Z6889,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3680,Z7733,Z3680,Z3680⟩⟩,⟨⟨(R u84 Z1031 84),(R Z4852 u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1868,(R Z5667 u91 91),Z1868,Z1868⟩,⟨Z2770,Z7013,Z2770,Z2770⟩,Z3890⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4362,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1238 84),Z5152,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5839 u107 107),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7307,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4560 u103 103),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u29 Z1477 29),(R Z5483 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2305 45),Z6769,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3540,Z7547,Z3540,Z3540⟩⟩,⟨⟨(R u80 Z713 80),(R Z4761 u72 72),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1761,(R (R Z5592 u91 91) u107 107),Z1761,Z1761⟩,⟨(R u49 Z2532 49),Z6911,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3724,Z7818,Z3724,Z3724⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4874 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1946,(R Z5698 u91 91),Z1946,Z1946⟩,⟨Z2786,Z7085,Z2786,Z2786⟩,(R Z4015 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4131,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1137,Z5092,Z1137,Z1137⟩,⟨Z1973,(R Z5730 u103 103),Z1973,Z1973⟩,⟨(R u119 Z2872 119),Z7139,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z249,Z4452,Z249,Z249⟩,⟨Z1329,(R Z5181 u107 107),Z1329,Z1329⟩,⟨Z2171,Z6207,Z2171,Z2171⟩,⟨Z3352,Z7355,Z3352,Z3352⟩⟩,⟨⟨Z502,Z4604,Z502,Z502⟩,⟨(R u93 Z1528 93),Z5517,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2356 109),Z6824,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3596,Z7645,Z3596,Z3596⟩⟩,⟨⟨(R Z907 u20 20),(R Z4816 u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1826,(R Z5619 u107 107),Z1826,Z1826⟩,⟨(R (R Z2654 u20 20) u60 60),Z6964,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4162,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1173 u55 55),Z5113,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2032,Z5772,Z2032,Z2032⟩,⟨(R u124 Z2986 124),Z7206,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4496 u91 91),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1358,Z5436,Z1358,Z1358⟩,⟨(R Z2210 u59 59),Z6713,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3436,Z7493,Z3436,Z3436⟩⟩,⟨⟨(R u12 Z568 12),Z4659,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u64 Z1624 64),Z5538,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R Z2457 u16 16),Z6856,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3645,Z7697,Z3645,Z3645⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z4838 u72 72) u91 91),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1848,(R Z5653 u91 91),Z1848,Z1848⟩,⟨Z2748,Z6987,Z2748,Z2748⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4326,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1211,(R Z5134 u91 91),Z1211,Z1211⟩,⟨Z2048,(R Z5805 u107 107),Z2048,Z2048⟩,⟨(R (R u124 Z3104 124) u128 128),Z7248,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z354,Z4534,Z354,Z354⟩,⟨(R (R Z1435 u20 20) u60 60),Z5464,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u124 Z2280 124),Z6750,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3500,Z7523,Z3500,Z3500⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4703,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1734,Z5567,Z1734,Z1734⟩,⟨(R u113 Z2517 113),Z6894,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3688,Z7741,Z3688,Z3688⟩⟩,⟨⟨(R u84 Z1035 84),(R Z4857 u72 72),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u45 Z1873 45),(R (R Z5674 u91 91) u107 107),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2774,Z7022,Z2774,Z2774⟩,(R Z3991 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4403,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1251 u72 72),Z5158,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u45 Z2095 45),(R Z5853 u107 107),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u64 Z3280 64),Z7312,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4566 u107 107),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1485 93),Z5489,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2312 45),Z6773,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3563,Z7571,Z3563,Z3563⟩⟩,⟨⟨(R u80 (R u79 Z806 79) 80),(R Z4766 u72 72),(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨Z1770,Z5598,Z1770,Z1770⟩,⟨(R u113 Z2553 113),Z6924,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3738⟩,⟨⟨Z1101,(R (R Z4879 u72 72) u103 103),Z1101,Z1101⟩,⟨Z1950,(R Z5709 u103 103),Z1950,Z1950⟩,⟨(R u127 (R u119 Z2828 119) 127),Z7089,(R u127 (R u119 Z2828 119) 127),(R u127 (R u119 Z2828 119) 127)⟩,(R (R Z4020 u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4142 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1145,(R Z5096 u107 107),Z1145,Z1145⟩,⟨Z1978,Z5736,Z1978,Z1978⟩,⟨(R Z2916 u59 59),Z7153,(R Z2916 u59 59),(R Z2916 u59 59)⟩⟩,⟨⟨Z261,Z4463,Z261,Z261⟩,⟨Z1341,Z5420,Z1341,Z1341⟩,⟨Z2179,Z6371,Z2179,Z2179⟩,⟨Z3375,Z7364,Z3375,Z3375⟩⟩,⟨⟨(R Z506 u76 76),(R Z4623 u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1532 93),(R Z5523 u91 91),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2360 109),Z6831,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3616,Z7655,Z3616,Z3616⟩⟩,⟨⟨(R u84 Z923 84),(R Z4822 u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1830,(R Z5627 u103 103),Z1830,Z1830⟩,⟨(R u124 Z2668 124),Z6972,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4167 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u119 Z1181 119),Z5118,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2036,Z5779,Z2036,Z2036⟩,⟨Z2991,Z7218,Z2991,Z2991⟩⟩,⟨⟨Z300,(R Z4506 u91 91),Z300,Z300⟩,⟨Z1374,(R Z5444 u91 91),Z1374,Z1374⟩,⟨(R Z2214 u59 59),Z6718,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3452,Z7503,Z3452,Z3452⟩⟩,⟨⟨(R u12 Z575 12),(R Z4675 u107 107),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R (R Z1654 u95 95) u128 128),Z5546,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨(R u80 Z2479 80),Z6863,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3654,Z7705,Z3654,Z3654⟩⟩,⟨⟨(R u84 Z1020 84),(R (R Z4842 u72 72) u91 91),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1857,(R (R Z5657 u91 91) u107 107),Z1857,Z1857⟩,⟨Z2754,Z6995,Z2754,Z2754⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4331,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1221,Z5141,Z1221,Z1221⟩,⟨Z2055,(R (R Z5817 u103 103) u107 107),Z2055,Z2055⟩,⟨Z3158,Z7257,Z3158,Z3158⟩⟩,⟨⟨Z360,Z4539,Z360,Z360⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5469,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2297 45),Z6755,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3527,Z7532,Z3527,Z3527⟩⟩,⟨⟨(R Z694 u16 16),Z4716,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1749,(R Z5573 u107 107),Z1749,Z1749⟩,⟨(R u49 Z2524 49),Z6903,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3708,Z7754,Z3708,Z3708⟩⟩,⟨⟨(R u84 Z1039 84),(R Z4863 u72 72),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1920 u103 103),(R (R (R Z5681 u91 91) u103 103) u107 107),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2778,Z7044,Z2778,Z2778⟩,(R (R Z4003 u72 72) u91 91)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4423 u91 91),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u29 Z1267 29),Z5163,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2136,Z6035,Z2136,Z2136⟩,⟨(R u64 (R (R Z3289 u60 60) u63 63) 64),Z7332,(R u64 (R (R Z3289 u60 60) u63 63) 64),(R u64 (R (R Z3289 u60 60) u63 63) 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4574,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1500,(R Z5497 u107 107),Z1500,Z1500⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z6799,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125)⟩,⟨Z3572,Z7590,Z3572,Z3572⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4802 u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R (R (R Z1812 u103 103) u107 107) u115 115),(R Z5602 u107 107),(R (R (R Z1812 u103 103) u107 107) u115 115),(R (R (R Z1812 u103 103) u107 107) u115 115)⟩,⟨(R u113 Z2557 113),Z6947,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3758⟩,⟨⟨Z1110,(R Z4885 u72 72),Z1110,Z1110⟩,⟨Z1957,Z5713,Z1957,Z1957⟩,⟨Z2852,Z7110,Z2852,Z2852⟩,(R (R Z4027 u72 72) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4034 u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1118,(R Z4894 u72 72),Z1118,Z1118⟩,⟨Z1965,Z5720,Z1965,Z1965⟩,⟨(R u64 Z2858 64),Z7122,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u1 Z195 1),Z4435,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1310,(R Z5170 u103 103),Z1310,Z1310⟩,⟨Z2156,Z6081,Z2156,Z2156⟩,⟨Z3325,Z7338,Z3325,Z3325⟩⟩,⟨⟨(R u12 Z460 12),(R Z4591 u103 103),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1505 29),Z5510,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2333 45),Z6811,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3579,Z7612,Z3579,Z3579⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4807 u72 72) u107 107),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1819,(R Z5609 u103 103),Z1819,Z1819⟩,⟨(R u49 Z2591 49),Z6952,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4150,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1153,Z5104,Z1153,Z1153⟩,⟨(R Z1998 u55 55),Z5745,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R Z2968 u60 60),Z7177,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z281,(R Z4480 u91 91),Z281,Z281⟩,⟨Z1347,Z5427,Z1347,Z1347⟩,⟨Z2185,Z6451,Z2185,Z2185⟩,⟨Z3394,Z7380,Z3394,Z3394⟩⟩,⟨⟨(R Z511 u76 76),(R Z4636 u103 103),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1552,(R Z5530 u91 91),Z1552,Z1552⟩,⟨(R u109 Z2365 109),Z6840,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3632,Z7673,Z3632,Z3632⟩⟩,⟨⟨Z934,(R Z4829 u72 72),Z934,Z934⟩,⟨Z1835,Z5636,Z1835,Z1835⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6977,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4172,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1195 u95 95),Z5125,(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2041,(R Z5792 u103 103),Z2041,Z2041⟩,⟨(R u124 (R u123 Z3082 123) 124),Z7231,(R u124 (R u123 Z3082 123) 124),(R u124 (R u123 Z3082 123) 124)⟩⟩,⟨⟨Z316,Z4516,Z316,Z316⟩,⟨(R Z1385 u59 59),(R Z5452 u91 91),(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u12 Z2246 12),Z6724,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3488,Z7509,Z3488,Z3488⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4686 u107 107),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5555,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2497 49),Z6884,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3675,Z7715,Z3675,Z3675⟩⟩,⟨⟨(R u84 Z1027 84),(R Z4849 u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1865,(R (R Z5664 u91 91) u103 103),Z1865,Z1865⟩,⟨Z2764,Z7009,Z2764,Z2764⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4351,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1229,(R Z5149 u103 103),Z1229,Z1229⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5828 u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R (R Z3205 u125 125) u128 128),Z7272,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z372,Z4555,Z372,Z372⟩,⟨(R u29 Z1473 29),Z5477,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2302 45),Z6766,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3536,Z7541,Z3536,Z3536⟩⟩,⟨⟨(R u80 Z710 80),(R Z4758 u72 72),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1755,(R Z5587 u91 91),Z1755,Z1755⟩,⟨(R u49 Z2529 49),Z6908,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3719,Z7779,Z3719,Z3719⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4870 u72 72) u107 107),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1937,(R Z5691 u91 91),Z1937,Z1937⟩,⟨Z2783,Z7082,Z2783,Z2783⟩,(R Z4011 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4043 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1124,Z5089,Z1124,Z1124⟩,⟨Z1969,(R (R Z5726 u103 103) u107 107),Z1969,Z1969⟩,⟨(R u119 Z2867 119),Z7131,(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4447 u107 107),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1322,Z5176,Z1322,Z1322⟩,⟨Z2161,Z6187,Z2161,Z2161⟩,⟨Z3337,Z7345,Z3337,Z3337⟩⟩,⟨⟨Z478,(R Z4599 u107 107),Z478,Z478⟩,⟨(R u29 Z1509 29),Z5514,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2337 45),Z6821,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3593,Z7638,Z3593,Z3593⟩⟩,⟨⟨Z901,(R Z4813 u72 72),Z901,Z901⟩,⟨Z1823,Z5615,Z1823,Z1823⟩,⟨(R Z2651 u20 20),Z6959,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4155,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1169,(R Z5109 u107 107),Z1169,Z1169⟩,⟨(R Z2002 u55 55),(R Z5763 u103 103),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u124 Z2983 124),Z7182,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z292,(R (R Z4491 u91 91) u107 107),Z292,Z292⟩,⟨Z1355,Z5433,Z1355,Z1355⟩,⟨Z2191,Z6503,Z2191,Z2191⟩,⟨Z3432,Z7490,Z3432,Z3432⟩⟩,⟨⟨Z528,(R Z4652 u107 107),Z528,Z528⟩,⟨Z1606,Z5535,Z1606,Z1606⟩,⟨Z2435,Z6849,Z2435,Z2435⟩,⟨Z3641,Z7690,Z3641,Z3641⟩⟩,⟨⟨(R Z958 u20 20),(R Z4833 u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1840,Z5643,Z1840,Z1840⟩,⟨(R u119 (R u113 Z2720 113) 119),Z6984,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4176,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1205,(R Z5131 u91 91),Z1205,Z1205⟩,⟨Z2045,Z5800,Z2045,Z2045⟩,⟨(R u124 Z3092 124),Z7240,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u79 Z340 79),Z4527,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u12 Z1416 12),Z5459,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u12 Z2257 12),Z6736,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3495,Z7515,Z3495,Z3495⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4695,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1712,(R Z5562 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2509 113),Z6891,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3682,Z7734,Z3682,Z3682⟩⟩,⟨⟨(R u84 Z1032 84),(R (R Z4853 u72 72) u107 107),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1869,(R Z5668 u91 91),Z1869,Z1869⟩,⟨Z2771,Z7016,Z2771,Z2771⟩,(R Z3978 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4375 u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1240 84),Z5153,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R Z2082 u72 72),(R Z5841 u107 107),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R Z3209 u125 125),Z7308,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R Z378 u16 16),Z4562,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u29 Z1478 29),(R Z5484 u103 103),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2306 45),Z6770,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3542,Z7552,Z3542,Z3542⟩⟩,⟨⟨(R Z722 u77 77),(R (R Z4762 u72 72) u107 107),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1762,(R Z5593 u91 91),Z1762,Z1762⟩,⟨(R u113 Z2549 113),Z6918,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3733,Z7820,Z3733,Z3733⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4876 u72 72) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1947,(R Z5700 u91 91),Z1947,Z1947⟩,⟨(R u127 (R u119 Z2815 119) 127),Z7086,(R u127 (R u119 Z2815 119) 127),(R u127 (R u119 Z2815 119) 127)⟩,(R Z4016 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4135,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1142,Z5093,Z1142,Z1142⟩,⟨Z1974,(R Z5732 u107 107),Z1974,Z1974⟩,⟨(R u119 Z2876 119),Z7145,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z256,Z4454,Z256,Z256⟩,⟨Z1330,Z5183,Z1330,Z1330⟩,⟨Z2176,Z6353,Z2176,Z2176⟩,⟨Z3357,Z7356,Z3357,Z3357⟩⟩,⟨⟨Z503,Z4607,Z503,Z503⟩,⟨(R u93 Z1529 93),Z5519,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2357 109),Z6826,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3613,Z7646,Z3613,Z3613⟩⟩,⟨⟨Z908,(R Z4817 u72 72),Z908,Z908⟩,⟨Z1827,Z5620,Z1827,Z1827⟩,⟨(R u124 Z2665 124),Z6965,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4163,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1177,(R Z5115 u91 91),Z1177,Z1177⟩,⟨Z2033,(R Z5774 u107 107),Z2033,Z2033⟩,⟨(R u124 Z2987 124),Z7207,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4498 u91 91),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1359,Z5438,Z1359,Z1359⟩,⟨Z2211,Z6714,Z2211,Z2211⟩,⟨Z3437,Z7494,Z3437,Z3437⟩⟩,⟨⟨(R u12 Z569 12),Z4660,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R Z1627 u16 16),Z5540,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2472,Z6857,Z2472,Z2472⟩,⟨Z3649,Z7698,Z3649,Z3649⟩⟩,⟨⟨(R (R Z988 u91 91) u115 115),(R (R Z4839 u72 72) u91 91),(R (R Z988 u91 91) u115 115),(R (R Z988 u91 91) u115 115)⟩,⟨Z1850,(R Z5654 u91 91),Z1850,Z1850⟩,⟨Z2749,Z6989,Z2749,Z2749⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4327,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1215,(R Z5136 u91 91),Z1215,Z1215⟩,⟨Z2049,Z5807,Z2049,Z2049⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7249,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z356,Z4535,Z356,Z356⟩,⟨(R u84 Z1450 84),(R Z5465 u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u124 Z2282 124),Z6751,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3501,Z7524,Z3501,Z3501⟩⟩,⟨⟨Z671,Z4704,Z671,Z671⟩,⟨Z1735,Z5568,Z1735,Z1735⟩,⟨(R (R (R u113 Z2521 113) u115 115) u121 121),Z6895,(R (R (R u113 Z2521 113) u115 115) u121 121),(R (R (R u113 Z2521 113) u115 115) u121 121)⟩,⟨Z3689,Z7742,Z3689,Z3689⟩⟩,⟨⟨(R u84 Z1036 84),(R Z4859 u72 72),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u45 Z1885 45),(R Z5675 u91 91),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2775,Z7024,Z2775,Z2775⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨Z141,Z4404,Z141,Z141⟩,⟨Z1254,(R Z5159 u107 107),Z1254,Z1254⟩,⟨(R u45 Z2096 45),(R Z5855 u107 107),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u64 Z3284 64),Z7313,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4567 u107 107),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1486 93),Z5490,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),Z6774,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3564,Z7573,Z3564,Z3564⟩⟩,⟨⟨(R u80 (R u79 Z807 79) 80),(R Z4799 u72 72),(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨Z1782,Z5599,Z1782,Z1782⟩,⟨(R u113 Z2554 113),Z6925,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3739⟩,⟨⟨Z1105,(R (R Z4881 u72 72) u103 103),Z1105,Z1105⟩,⟨Z1951,Z5710,Z1951,Z1951⟩,⟨(R u119 (R (R Z2836 u103 103) u115 115) 119),Z7090,(R u119 (R (R Z2836 u103 103) u115 115) 119),(R u119 (R (R Z2836 u103 103) u115 115) 119)⟩,(R Z4022 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4143 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1146,Z5097,Z1146,Z1146⟩,⟨Z1982,(R Z5738 u107 107),Z1982,Z1982⟩,⟨Z2946,Z7155,Z2946,Z2946⟩⟩,⟨⟨Z262,(R Z4470 u91 91),Z262,Z262⟩,⟨Z1342,Z5421,Z1342,Z1342⟩,⟨Z2180,Z6377,Z2180,Z2180⟩,⟨Z3382,Z7370,Z3382,Z3382⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4627 u103 103) u107 107),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1533 93),(R (R Z5524 u91 91) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2361 109),Z6832,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3617,Z7660,Z3617,Z3617⟩⟩,⟨⟨(R u84 Z924 84),(R Z4824 u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1831,(R Z5628 u103 103),Z1831,Z1831⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6973,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4168 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u119 Z1184 119),(R Z5119 u103 103),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2037,Z5781,Z2037,Z2037⟩,⟨Z2992,Z7220,Z2992,Z2992⟩⟩,⟨⟨Z303,(R Z4507 u91 91),Z303,Z303⟩,⟨Z1381,(R Z5445 u91 91),Z1381,Z1381⟩,⟨(R Z2215 u59 59),Z6719,(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨Z3454,Z7504,Z3454,Z3454⟩⟩,⟨⟨(R u12 Z579 12),(R Z4676 u107 107),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5547,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2482 u111 111) u128 128),Z6864,(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,⟨Z3656,Z7706,Z3656,Z3656⟩⟩,⟨⟨(R u84 Z1021 84),(R (R (R Z4843 u72 72) u91 91) u107 107),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1859,(R Z5658 u91 91),Z1859,Z1859⟩,⟨Z2755,Z6996,Z2755,Z2755⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4334,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1223 u20 20),(R Z5142 u107 107),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2067,(R Z5819 u103 103),Z2067,Z2067⟩,⟨(R u64 Z3169 64),Z7258,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z363,Z4540,Z363,Z363⟩,⟨(R u29 Z1468 29),Z5471,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2298 45),Z6756,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3528,Z7533,Z3528,Z3528⟩⟩,⟨⟨(R Z695 u16 16),(R Z4753 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1750,(R Z5575 u107 107),Z1750,Z1750⟩,⟨(R u49 Z2525 49),Z6904,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3710,Z7769,Z3710,Z3710⟩⟩,⟨⟨(R u84 Z1040 84),(R Z4864 u72 72),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1924,(R (R Z5682 u91 91) u103 103),Z1924,Z1924⟩,⟨Z2779,Z7045,Z2779,Z2779⟩,(R (R Z4004 u72 72) u91 91)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4426,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1286 93),(R Z5165 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2145,Z6039,Z2145,Z2145⟩,⟨Z3317,Z7333,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z446 65),Z4575,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1501 29),Z5499,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,Z6800,Z2329,Z2329⟩,⟨Z3574,Z7597,Z3574,Z3574⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4803 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1814 u103 103) u115 115),Z5603,(R (R Z1814 u103 103) u115 115),(R (R Z1814 u103 103) u115 115)⟩,⟨(R u113 Z2558 113),Z6948,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3759⟩,⟨⟨Z1111,(R Z4887 u72 72),Z1111,Z1111⟩,⟨Z1960,Z5715,Z1960,Z1960⟩,⟨Z2853,Z7111,Z2853,Z2853⟩,(R (R Z4028 u72 72) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4035 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1119,(R Z4896 u72 72),Z1119,Z1119⟩,⟨Z1966,Z5721,Z1966,Z1966⟩,⟨Z2859,Z7123,Z2859,Z2859⟩⟩,⟨⟨Z218,(R Z4438 u103 103),Z218,Z218⟩,⟨Z1315,(R Z5172 u107 107),Z1315,Z1315⟩,⟨Z2157,Z6113,Z2157,Z2157⟩,⟨Z3328,Z7340,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z471 12),Z4594,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1506 29),Z5511,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2334 45),Z6818,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3585,Z7635,Z3585,Z3585⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4808 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1820,Z5610,Z1820,Z1820⟩,⟨Z2628,Z6953,Z2628,Z2628⟩,Z3764⟩⟩,⟨⟨⟨Z35,Z4151,Z35,Z35⟩,⟨Z1154,Z5105,Z1154,Z1154⟩,⟨Z1999,Z5748,Z1999,Z1999⟩,⟨(R Z2969 u60 60),Z7178,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z282,(R (R Z4483 u91 91) u103 103),Z282,Z282⟩,⟨Z1349,Z5429,Z1349,Z1349⟩,⟨Z2186,Z6473,Z2186,Z2186⟩,⟨Z3395,Z7383,Z3395,Z3395⟩⟩,⟨⟨Z512,(R Z4643 u103 103),Z512,Z512⟩,⟨(R u29 Z1554 29),Z5532,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2383 45),Z6841,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3633,Z7679,Z3633,Z3633⟩⟩,⟨⟨Z936,(R (R Z4830 u72 72) u103 103),Z936,Z936⟩,⟨Z1836,(R Z5638 u107 107),Z1836,Z1836⟩,⟨(R Z2705 u55 55),Z6979,(R Z2705 u55 55),(R Z2705 u55 55)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4173,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1201,(R Z5127 u91 91),Z1201,Z1201⟩,⟨Z2042,(R Z5794 u103 103),Z2042,Z2042⟩,⟨(R u124 (R u123 Z3086 123) 124),Z7233,(R u124 (R u123 Z3086 123) 124),(R u124 (R u123 Z3086 123) 124)⟩⟩,⟨⟨(R Z321 u15 15),Z4519,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R Z1386 u59 59),Z5454,(R Z1386 u59 59),(R Z1386 u59 59)⟩,⟨(R u12 Z2249 12),Z6725,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3489,Z7512,Z3489,Z3489⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4687 u107 107),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5557,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2499 49),Z6885,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3677,Z7718,Z3677,Z3677⟩⟩,⟨⟨(R u84 Z1028 84),(R Z4850 u72 72),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1866,(R Z5665 u91 91),Z1866,Z1866⟩,⟨Z2768,Z7010,Z2768,Z2768⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4352,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1232 84),Z5150,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5830 u103 103),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7275,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R Z374 u16 16),Z4556,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u29 Z1474 29),Z5479,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2303 45),Z6767,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3538,Z7543,Z3538,Z3538⟩⟩,⟨⟨(R u80 Z711 80),(R Z4759 u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1759,(R Z5588 u91 91),Z1759,Z1759⟩,⟨(R u49 Z2530 49),Z6909,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3721,Z7782,Z3721,Z3721⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4871 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,(R (R Z5694 u91 91) u107 107),Z1943,Z1943⟩,⟨Z2784,Z7083,Z2784,Z2784⟩,(R Z4012 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4044 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1132,(R Z5090 u91 91),Z1132,Z1132⟩,⟨Z1971,(R Z5727 u103 103),Z1971,Z1971⟩,⟨(R u119 Z2869 119),Z7137,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R u65 Z233 65),Z4450,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1327,(R Z5178 u107 107),Z1327,Z1327⟩,⟨Z2164,Z6191,Z2164,Z2164⟩,⟨Z3339,Z7353,Z3339,Z3339⟩⟩,⟨⟨Z491,(R Z4600 u107 107),Z491,Z491⟩,⟨(R u29 Z1510 29),(R Z5515 u107 107),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2338 45),Z6822,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3594,Z7640,Z3594,Z3594⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4814 u72 72) u91 91),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1824,(R Z5617 u103 103),Z1824,Z1824⟩,⟨(R (R Z2652 u20 20) u60 60),Z6961,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4159 u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1171 u55 55),Z5110,(R Z1171 u55 55),(R Z1171 u55 55)⟩,⟨(R Z2003 u55 55),(R Z5766 u103 103),(R Z2003 u55 55),(R Z2003 u55 55)⟩,⟨(R u124 Z2984 124),Z7183,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z293,(R Z4494 u91 91),Z293,Z293⟩,⟨Z1356,Z5434,Z1356,Z1356⟩,⟨Z2196,Z6575,Z2196,Z2196⟩,⟨Z3433,Z7491,Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z562 u76 76) u91 91) u107 107),Z4655,(R (R (R Z562 u76 76) u91 91) u107 107),(R (R (R Z562 u76 76) u91 91) u107 107)⟩,⟨(R u64 Z1615 64),(R Z5536 u107 107),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u64 Z2449 64),Z6850,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3642,Z7691,Z3642,Z3642⟩⟩,⟨⟨(R Z959 u20 20),(R Z4834 u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1845,Z5645,Z1845,Z1845⟩,⟨Z2734,Z6985,Z2734,Z2734⟩,Z3847⟩⟩,⟨⟨⟨Z88,Z4182,Z88,Z88⟩,⟨Z1209,(R (R Z5132 u91 91) u107 107),Z1209,Z1209⟩,⟨Z2046,(R Z5802 u107 107),Z2046,Z2046⟩,⟨(R u124 Z3094 124),Z7241,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4530 u107 107),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u12 Z1419 12),Z5460,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u12 Z2260 12),Z6740,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3496,Z7516,Z3496,Z3496⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4696,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1723,(R Z5564 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2510 113),Z6892,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3684,Z7735,Z3684,Z3684⟩⟩,⟨⟨(R u84 Z1033 84),(R Z4854 u72 72),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1870,(R Z5670 u91 91),Z1870,Z1870⟩,⟨Z2772,Z7017,Z2772,Z2772⟩,(R Z3979 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4383,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1242,Z5155,Z1242,Z1242⟩,⟨Z2083,Z5845,Z2083,Z2083⟩,⟨(R u64 Z3278 64),Z7309,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R Z379 u16 16),Z4563,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u29 Z1479 29),(R Z5486 u103 103),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2308 45),Z6771,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3543,Z7554,Z3543,Z3543⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z4763 u72 72),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1763,(R Z5594 u91 91),Z1763,Z1763⟩,⟨(R u113 Z2550 113),Z6919,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3735⟩,⟨⟨Z1091,(R (R (R Z4877 u72 72) u103 103) u107 107),Z1091,Z1091⟩,⟨Z1948,(R Z5703 u91 91),Z1948,Z1948⟩,⟨(R u119 Z2817 119),Z7087,(R u119 Z2817 119),(R u119 Z2817 119)⟩,(R (R Z4018 u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4138,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1143,(R Z5094 u103 103),Z1143,Z1143⟩,⟨Z1975,Z5733,Z1975,Z1975⟩,⟨Z2882,Z7146,Z2882,Z2882⟩⟩,⟨⟨Z259,Z4455,Z259,Z259⟩,⟨Z1335,Z5185,Z1335,Z1335⟩,⟨Z2177,Z6355,Z2177,Z2177⟩,⟨Z3359,Z7362,Z3359,Z3359⟩⟩,⟨⟨Z504,Z4608,Z504,Z504⟩,⟨(R u93 Z1530 93),(R Z5521 u91 91),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),Z6829,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3614,Z7653,Z3614,Z3614⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4820 u72 72) u107 107),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1828,Z5621,Z1828,Z1828⟩,⟨Z2666,Z6966,Z2666,Z2666⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4164,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u119 Z1178 119),Z5116,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z2034,(R Z5775 u107 107),Z2034,Z2034⟩,⟨(R u124 Z2988 124),Z7208,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4499 u91 91),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1362,Z5439,Z1362,Z1362⟩,⟨(R Z2212 u59 59),Z6715,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3439,Z7495,Z3439,Z3439⟩⟩,⟨⟨(R u12 Z573 12),Z4667,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u80 Z1644 80),Z5544,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u80 Z2474 80),Z6858,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3651,Z7699,Z3651,Z3651⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z4840 u72 72) u91 91),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1853,(R (R Z5655 u91 91) u103 103),Z1853,Z1853⟩,⟨Z2750,Z6992,Z2750,Z2750⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4329,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1216,Z5138,Z1216,Z1216⟩,⟨Z2050,Z5809,Z2050,Z2050⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7250,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z357,Z4536,Z357,Z357⟩,⟨(R u124 Z1452 124),Z5466,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2285 124),Z6752,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3505,Z7525,Z3505,Z3505⟩⟩,⟨⟨(R Z692 u16 16),Z4714,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1736,Z5570,Z1736,Z1736⟩,⟨Z2522,Z6896,Z2522,Z2522⟩,⟨Z3690,Z7748,Z3690,Z3690⟩⟩,⟨⟨(R u84 Z1037 84),(R (R Z4860 u72 72) u103 103),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u109 Z1905 109),(R Z5676 u91 91),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2776,Z7039,Z2776,Z2776⟩,(R Z3999 u72 72)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4415,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u29 Z1255 29),Z5160,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2116 109),(R Z5858 u107 107),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 (R (R Z3285 u60 60) u63 63) 64),Z7314,(R u64 (R (R Z3285 u60 60) u63 63) 64),(R u64 (R (R Z3285 u60 60) u63 63) 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4568 u107 107),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1493 93),(R Z5494 u107 107),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),Z6776,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3566,Z7583,Z3566,Z3566⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),(R Z4800 u72 72),(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨Z1788,(R Z5600 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2555 113),Z6926,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3741⟩,⟨⟨Z1107,(R (R Z4883 u72 72) u107 107),Z1107,Z1107⟩,⟨Z1953,(R Z5711 u107 107),Z1953,Z1953⟩,⟨Z2840,Z7092,Z2840,Z2840⟩,(R Z4023 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4144 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1147,Z5098,Z1147,Z1147⟩,⟨Z1984,(R Z5739 u107 107),Z1984,Z1984⟩,⟨Z2953,Z7174,Z2953,Z2953⟩⟩,⟨⟨Z263,(R Z4471 u91 91),Z263,Z263⟩,⟨Z1343,(R Z5423 u103 103),Z1343,Z1343⟩,⟨Z2182,Z6379,Z2182,Z2182⟩,⟨Z3385,Z7371,Z3385,Z3385⟩⟩,⟨⟨(R Z508 u76 76),(R Z4631 u103 103),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1534 93),(R (R Z5526 u91 91) u107 107),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2362 109),Z6833,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3618,Z7662,Z3618,Z3618⟩⟩,⟨⟨Z926,(R (R Z4826 u72 72) u91 91),Z926,Z926⟩,⟨Z1832,(R Z5630 u103 103),Z1832,Z1832⟩,⟨(R u124 Z2671 124),Z6974,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4169,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u119 Z1187 119),(R Z5121 u107 107),(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z2038,Z5784,Z2038,Z2038⟩,⟨(R Z2997 u121 121),Z7227,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z304,(R Z4508 u91 91),Z304,Z304⟩,⟨(R Z1382 u59 59),(R (R Z5448 u91 91) u107 107),(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨Z2242,Z6721,Z2242,Z2242⟩,⟨Z3455,Z7505,Z3455,Z3455⟩⟩,⟨⟨(R u12 Z580 12),(R Z4678 u107 107),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5549,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2490 49),Z6866,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3660,Z7707,Z3660,Z3660⟩⟩,⟨⟨(R u84 Z1023 84),(R (R Z4844 u72 72) u91 91),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1860,(R Z5659 u91 91),Z1860,Z1860⟩,⟨Z2759,Z7002,Z2759,Z2759⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4342,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1224 u20 20),Z5144,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2068,(R (R Z5823 u103 103) u107 107),Z2068,Z2068⟩,⟨(R u64 Z3170 64),Z7259,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z365,Z4546,Z365,Z365⟩,⟨(R u29 Z1469 29),Z5474,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2299 45),Z6757,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3531,Z7534,Z3531,Z3531⟩⟩,⟨⟨Z696,(R Z4755 u72 72),Z696,Z696⟩,⟨Z1752,Z5577,Z1752,Z1752⟩,⟨(R u49 Z2526 49),Z6905,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3715,Z7770,Z3715,Z3715⟩⟩,⟨⟨(R u84 Z1041 84),(R Z4866 u72 72),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1925,(R (R Z5683 u91 91) u103 103),Z1925,Z1925⟩,⟨Z2780,Z7046,Z2780,Z2780⟩,(R Z4006 u72 72)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4430,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1304 u91 91) u121 121),(R (R Z5166 u103 103) u107 107),(R (R Z1304 u91 91) u121 121),(R (R Z1304 u91 91) u121 121)⟩,⟨Z2150,Z6059,Z2150,Z2150⟩,⟨Z3318,Z7335,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z447 65),Z4576,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1502 29),Z5501,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),Z6801,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3575,Z7598,Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4804 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1815 u107 107) u115 115),Z5604,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨Z2574,Z6949,Z2574,Z2574⟩,Z3760⟩,⟨⟨Z1114,(R (R Z4889 u72 72) u107 107),Z1114,Z1114⟩,⟨Z1961,(R Z5717 u103 103),Z1961,Z1961⟩,⟨(R u64 Z2854 64),Z7112,(R u64 Z2854 64),(R u64 Z2854 64)⟩,(R Z4030 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25573 ok25573)
