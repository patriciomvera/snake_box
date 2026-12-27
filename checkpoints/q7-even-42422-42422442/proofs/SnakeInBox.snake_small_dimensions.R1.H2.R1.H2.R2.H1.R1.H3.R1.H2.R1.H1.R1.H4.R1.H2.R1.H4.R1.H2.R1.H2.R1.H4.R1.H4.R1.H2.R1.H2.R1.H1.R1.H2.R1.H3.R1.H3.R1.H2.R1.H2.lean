import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s30409 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457291) (lf 9076897037348888281096) (lf 57349)) (node (lf 990895282651873428) (lf 117656200593443) (lf 8560118009296671146032) (lf 990895282651873428)) (node (lf 31339772813353) (lf 819749698503360556) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510321749) (lf 1130511268542185492) (lf 6510321749) (lf 6510321749))) (node (node (lf 2751668233) (lf 3178821) (lf 738668406630514702) (lf 2751668233)) (node (lf 1035927981061849222) (lf 83571340066840) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12684992669) (lf 819754096684089396) (lf 12684992669) (lf 12684992669)) (node (lf 15906676933) (lf 972867689868099620) (lf 15906676933) (lf 15906676933))) (node (node (lf 1225005489071423496) (lf 3383707) (lf 1044917583901622294) (lf 1225005489071423496)) (node (lf 8707709976289488437388) (lf 8855401011470265925660) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1613961) (lf 7896161338824648720460) (lf 1613961) (lf 1613961)) (node (lf 110621361578709332567834702) (lf 1130522267014070342) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 6715326495144419672198) (lf 13086867496) (lf 1062968266563715104) (lf 6715326495144419672198)) (node (lf 16308953267) (lf 1080950780444147742) (lf 16308953267) (lf 16308953267)) (node (lf 9003002017000365523092) (lf 1130522262853320712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1112522164304265398) (lf 5534689829625983565832) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1335443) (lf 3391773) (lf 9002677717688710758412) (lf 1335443)) (node (lf 8191210140077751713934) (lf 10939777148) (lf 9076870037741356564528) (lf 8191210140077751713934)) (node (lf 4362543145) (lf 8855392013067104190508) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 1130504671606538262) (lf 1826911) (lf 1826911))) (node (node (lf 5167489035) (lf 3359055) (lf 6789149494732342476814) (lf 5167489035)) (node (lf 57728185999397) (lf 8855148809891132719132) (lf 57728185999397) (lf 57728185999397)) (node (lf 12819226783) (lf 1080962874937835572) (lf 12819226783) (lf 12819226783)) (node (lf 16577798375) (lf 1130522264866586662) (lf 16577798375) (lf 16577798375))) (node (node (lf 46732801187861) (lf 83571205759000) (lf 8781478923887937257494) (lf 46732801187861)) (node (lf 131403519221931) (lf 1080950779504033822) (lf 131403519221931) (lf 131403519221931)) (node (lf 59928551661581) (lf 123153758814286) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584210993) (lf 1130538760896692312) (lf 7584210993) (lf 7584210993))) (node (node (lf 48932092846103) (lf 1080958479508570156) (lf 8707610890496253411364) (lf 48932092846103)) (node (lf 99517816152213) (lf 819754091852234792) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191327264458147414166) (lf 85221546655756) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852466233) (lf 738665108095631368) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 13221568645) (lf 3211559) (lf 8781388846397831544844) (lf 13221568645)) (node (lf 319523) (lf 810731499300388888) (lf 8560181070686570725444) (lf 319523)) (node (lf 94905178124558540946620442) (lf 8264961095818015064110) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 12986944728738600517664) (lf 137999849668640) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 918828892453707908) (lf 3318163) (lf 9002983963562884136974) (lf 918828892453707908)) (node (lf 15772016811) (lf 774704906136551452) (lf 15772016811) (lf 15772016811)) (node (lf 614467) (lf 100064014483510) (lf 614467) (lf 614467)) (node (lf 7315742763) (lf 1044931880975925296) (lf 7315742763) (lf 7315742763))) (node (node (lf 117110136283269) (lf 963856087935901724) (lf 1098968476816801824) (lf 117110136283269)) (node (lf 8781505959233624260750) (lf 810734802667208734) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920480632667160590) (lf 117656200904790) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7986913395) (lf 1130538762238869612) (lf 7986913395) (lf 7986913395))) (node (node (lf 101715094462613) (lf 1008905283517022260) (lf 9002839860469435924516) (lf 101715094462613)) (node (lf 1499191) (lf 105561572507688) (lf 1499191) (lf 1499191)) (node (lf 12691792317210438565912) (lf 1130537656284774412) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 8523849825) (lf 8560027915313891016712) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 2617434119) (lf 3391797) (lf 9076689873965052117004) (lf 2617434119)) (node (lf 1026919682631049378) (lf 8264925054926368129048) (lf 8781713156148537688168) (lf 1026919682631049378)) (node (lf 9224227824150015983770) (lf 95665967972398) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990819) (lf 130852286480416) (lf 1990819) (lf 1990819))) (node (node (lf 783713206178758790) (lf 3244397) (lf 1062930883167911956) (lf 783713206178758790)) (node (lf 130304007577771) (lf 8265006121918684200988) (lf 130304007577771) (lf 130304007577771)) (node (lf 12027736546106338197510) (lf 1080969471202017344) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132507057823917) (lf 1071957876786708536) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 87421443301523) (lf 963857187447529502) (lf 1107982273275625504) (lf 87421443301523)) (node (lf 132503030849709) (lf 954849988058923038) (lf 132503030849709) (lf 132503030849709)) (node (lf 8929188018558074372242) (lf 1130485978969063432) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329169461) (lf 8707493781512778776584) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 221203) (lf 954875282128011340) (lf 8707655927592038826022) (lf 221203)) (node (lf 105015777091751) (lf 117656066375720) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608356753915930) (lf 972862741193359374) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 794689) (lf 7231952413996934955016) (lf 794689) (lf 794689))))) (node (node (node (node (lf 1106053) (lf 3490065) (lf 6493893502061884063756) (lf 1106053)) (node (lf 18144022421519) (lf 123156242071648) (lf 7969885249331675054128) (lf 18144022421519)) (node (lf 35737953558553) (lf 8855301941074556616748) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241820749) (lf 1130531059751780372) (lf 6241820749) (lf 6241820749))) (node (node (lf 83572078723204) (lf 3293509) (lf 972855590743441422) (lf 83572078723204)) (node (lf 22542605918217) (lf 963853891463200792) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362592287) (lf 864790092957876276) (lf 4362592287) (lf 4362592287)) (node (lf 15369543845) (lf 1071946881670430756) (lf 15369543845) (lf 15369543845))) (node (node (lf 10134659219) (lf 3506559) (lf 6493992586751244533782) (lf 10134659219)) (node (lf 26941189316623) (lf 1008892086894460956) (lf 26941189316623) (lf 26941189316623)) (node (lf 1908873) (lf 963882478765523020) (lf 1908873) (lf 1908873)) (node (lf 131957436268774) (lf 1130533262130511942) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 7896026205551489900678) (lf 10939760680) (lf 1062977062656868384) (lf 7896026205551489900678)) (node (lf 29140480991253) (lf 918828887084204072) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106488855) (lf 1130533257969762312) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913369) (lf 6789068426640514777096) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1409359877) (lf 3522845) (lf 792710503452639244) (lf 1409359877)) (node (lf 2214846489) (lf 702645107438092312) (lf 8560181064089500958776) (lf 2214846489)) (node (lf 101717107974297) (lf 963864886579478572) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510338079) (lf 1130522263792844822) (lf 6510338079) (lf 6510338079))) (node (node (lf 42334217805837) (lf 3391829) (lf 8560081961807954444302) (lf 42334217805837)) (node (lf 57727649128457) (lf 783712100156768284) (lf 57727649128457) (lf 57727649128457)) (node (lf 4362543137) (lf 7896071254737473241142) (lf 4362543137) (lf 4362543137)) (node (lf 16040911047) (lf 1071947981182058534) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321931657363) (lf 878288799225069596) (lf 9076770944255903072278) (lf 86321931657363)) (node (lf 105015240155279) (lf 8264916051025648255006) (lf 105015240155279) (lf 105015240155279)) (node (lf 13758980237) (lf 8265105231896812109908) (lf 13758980237) (lf 13758980237)) (node (lf 7584161841) (lf 1130534363923857512) (lf 7584161841) (lf 7584161841))) (node (node (lf 31337759285257) (lf 819750800632234030) (lf 7231916400593078714404) (lf 31337759285257)) (node (lf 103916265447573) (lf 98964368425000) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 1130494775330652172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7047159865) (lf 891787497707929608) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 11074183301) (lf 3457321) (lf 8707610877302113878028) (lf 11074183301)) (node (lf 1368227) (lf 963853888912687128) (lf 8560262136579375169606) (lf 1368227)) (node (lf 1548443) (lf 8265006131814288850990) (lf 1548443) (lf 1548443)) (node (lf 106994141370981130044981282) (lf 138000520839200) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3154370575) (lf 3490145) (lf 9076861011850404134926) (lf 3154370575)) (node (lf 33538393350181) (lf 8264925057125391384604) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663171) (lf 8855401025763917086774) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 1071953478740197424) (lf 15772246187) (lf 15772246187))) (node (node (lf 7822230218758660702340) (lf 85770229014556) (lf 972868784883023904) (lf 7822230218758660702340)) (node (lf 3288719405) (lf 8855256897381701435422) (lf 3288719405) (lf 3288719405)) (node (lf 16175079629) (lf 131949852065904) (lf 16175079629) (lf 16175079629)) (node (lf 16577880275) (lf 1130538762373087342) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094446217) (lf 100066497888310) (lf 8560262117887677497380) (lf 101715094446217)) (node (lf 65424767508519) (lf 112158642372648) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101272279) (lf 698140415144149006) (lf 15101272279) (lf 15101272279)) (node (lf 1040449) (lf 6494001586253917896712) (lf 1040449) (lf 1040449)))) (node (node (node (lf 10134560903) (lf 3424567) (lf 9076770938758344933388) (lf 10134560903)) (node (lf 1368103) (lf 7084360455804573614104) (lf 9076870070726705397868) (lf 1368103)) (node (lf 4362575901) (lf 8265105211006091182126) (lf 4362575901) (lf 4362575901)) (node (lf 7852597349) (lf 135250333057056) (lf 7852597349) (lf 7852597349))) (node (node (lf 2214715401) (lf 3285391) (lf 6493992585651732906004) (lf 2214715401)) (node (lf 97318390243469) (lf 7822338307344378200092) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035945575395639430) (lf 8855392024062220468288) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8855504637150434525356) (lf 891820488761327684) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 100615985504407) (lf 89620801896478) (lf 1071957873766367264) (lf 100615985504407)) (node (lf 131953275027628) (lf 86869740732446) (lf 131953275027628) (lf 131953275027628)) (node (lf 64327403610181) (lf 747672307484549128) (lf 64327403610181) (lf 64327403610181)) (node (lf 1103514964915290292) (lf 639585916024897544) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1269899) (lf 112158642372675) (lf 7969822193439333613606) (lf 1269899)) (node (lf 135802102669463) (lf 131949717749800) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056413) (lf 1071941932995690510) (lf 2056413) (lf 2056413)) (node (lf 3219847) (lf 8781478916191355863048) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 3195157) (lf 8559928838321111941132) (lf 1597573)) (node (lf 86441664369572614550798358) (lf 123153758814275) (lf 9002983982254581809200) (lf 86441664369572614550798358)) (node (lf 3825655833) (lf 7822338316140471222316) (lf 3825655833) (lf 3825655833)) (node (lf 6241755165) (lf 1130537656821645332) (lf 6241755165) (lf 6241755165))) (node (node (lf 9597722763) (lf 3260743) (lf 1107963581577822222) (lf 9597722763)) (node (lf 57727649128487) (lf 1080947481909264408) (lf 57727649128487) (lf 57727649128487)) (node (lf 4228243487) (lf 1008905279020580916) (lf 4228243487) (lf 4228243487)) (node (lf 7047274567) (lf 1130500274633703462) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161436819) (lf 89620398538776) (lf 6494001593950499291158) (lf 14161436819)) (node (lf 61027123585063) (lf 774706000279437342) (lf 61027123585063) (lf 61027123585063)) (node (lf 5302214667) (lf 1080976069077368908) (lf 5302214667) (lf 5302214667)) (node (lf 131957436235950) (lf 1130538759688732742) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 13745439023113) (lf 13087260712) (lf 1108015258624950304) (lf 13745439023113)) (node (lf 64324987297813) (lf 94566321848360) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 1130537656016338952) (lf 65426780905495) (lf 65426780905495)) (node (lf 974905) (lf 675614713043927048) (lf 974905) (lf 974905)))) (node (node (node (lf 2483134469) (lf 3473695) (lf 1062926485121400844) (lf 2483134469)) (node (lf 2214830105) (lf 8264843990133075312664) (lf 9002983986652628320312) (lf 2214830105)) (node (lf 101717040857240) (lf 1080958477025542188) (lf 101717040857240) (lf 101717040857240)) (node (lf 8523604047) (lf 1071941933532561430) (lf 8523604047) (lf 8523604047))) (node (node (lf 112710479093893) (lf 3211609) (lf 7969822180245194080270) (lf 112710479093893)) (node (lf 1400875) (lf 963856087935942684) (lf 1400875) (lf 1400875)) (node (lf 869299194305118384) (lf 864791192469504054) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15503777959) (lf 1130538757541249062) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321931657349) (lf 783715955829489692) (lf 9076897045045469675542) (lf 86321931657349)) (node (lf 131403384971431) (lf 783713201815928862) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306960629957) (lf 1008922873220038740) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507192074417) (lf 1130538761970434152) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 48930482233353) (lf 1008901984982138926) (lf 8707655926492527198244) (lf 48930482233353)) (node (lf 134702859460773) (lf 1080963973643681832) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106603545) (lf 882790748511567884) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056435) (lf 1071931485487104008) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1105927) (lf 3457325) (lf 8707655913298387664908) (lf 1105927)) (node (lf 29140078370853) (lf 83571339755544) (lf 9076861042636729712710) (lf 29140078370853)) (node (lf 1564827) (lf 918829986730311726) (lf 1564827) (lf 1564827)) (node (lf 1876163) (lf 107762541953056) (lf 1876163) (lf 1876163))) (node (node (lf 43433863667727) (lf 3195235) (lf 675621310113693716) (lf 43433863667727)) (node (lf 59926403915789) (lf 7527082315773431414812) (lf 59926403915789) (lf 59926403915789)) (node (lf 11953868503918561476612) (lf 1008906380545622070) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 62129722466349) (lf 1130538758212337712) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 30238650343447) (lf 107212987236382) (lf 828759092217905184) (lf 30238650343447)) (node (lf 3288703017) (lf 8855301933377975222302) (lf 3288703017) (lf 3288703017)) (node (lf 5839167571) (lf 129752774959212) (lf 5839167571) (lf 5839167571)) (node (lf 8389566579) (lf 5534653800828964536328) (lf 8389566579) (lf 8389566579))) (node (node (lf 828746454143238280) (lf 1008911876090257472) (lf 8707908128071660404772) (lf 828746454143238280)) (node (lf 65424633159703) (lf 8456355880) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622493337) (lf 738668412469018638) (lf 123709622493337) (lf 123709622493337)) (node (lf 1024113) (lf 8560036922513145774088) (lf 1024113) (lf 1024113)))) (node (node (node (lf 11208351879) (lf 3440955) (lf 9003074034455920082956) (lf 11208351879)) (node (lf 88859811084653856798556166) (lf 7822284261949826400280) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4094009373) (lf 1008901982364893230) (lf 4094009373) (lf 4094009373)) (node (lf 7315693637) (lf 747687708499165220) (lf 7315693637) (lf 7315693637))) (node (node (lf 3288440841) (lf 3187075) (lf 8707836061681529323540) (lf 3288440841)) (node (lf 103915460010125) (lf 918820094212669468) (lf 103915460010125) (lf 103915460010125)) (node (lf 1777863) (lf 963875881829974080) (lf 1777863) (lf 1777863)) (node (lf 1957999) (lf 1130531062973005892) (lf 1957999) (lf 1957999))) (node (node (lf 118209782161559) (lf 95668450738216) (lf 1098986069003108384) (lf 118209782161559)) (node (lf 1466419) (lf 8855392005370522796062) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 1130500272620437512) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800691) (lf 6789041405042750504968) (lf 8523800691) (lf 8523800691))) (node (node (lf 85837127537679366701088780) (lf 8322138179) (lf 9076626837863919976486) (lf 85837127537679366701088780)) (node (lf 7010591510958326464662) (lf 8264925065921484406828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056415) (lf 1130538755930636302) (lf 2056415) (lf 2056415)) (node (lf 3449251) (lf 8707836055084459556872) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597575) (lf 3408153) (lf 666609712812425228) (lf 1597575)) (node (lf 855771350710796430) (lf 131954482577520) (lf 9076843016143592292400) (lf 855771350710796430)) (node (lf 31339638497305) (lf 918828890439909420) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101304989) (lf 738675561106538518) (lf 15101304989) (lf 15101304989))) (node (node (lf 13624270987) (lf 3391821) (lf 8560027918612425900046) (lf 13624270987)) (node (lf 31339370061861) (lf 6641539521041959993372) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953575599) (lf 954862085505450036) (lf 12953575599) (lf 12953575599)) (node (lf 7986798663) (lf 1130511269750145062) (lf 7986798663) (lf 7986798663))) (node (node (lf 29139004497941) (lf 810737553325326360) (lf 7969786155846221561878) (lf 29139004497941)) (node (lf 91277957943850287122169870) (lf 918821190502776862) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551710789) (lf 1080981565829988430) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584211053) (lf 1130533263338471512) (lf 7584211053) (lf 7584211053))) (node (node (lf 31338296188951) (lf 864785697394393132) (lf 6789149506826970382372) (lf 31338296188951)) (node (lf 93091568025198314593222676) (lf 1008901980485435432) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 118211661586583) (lf 698139315498287116) (lf 118211661586583) (lf 118211661586583)) (node (lf 958569) (lf 7969669054559328321544) (lf 958569) (lf 958569)))) (node (node (node (lf 4630814725) (lf 3195173) (lf 6493992581253686394892) (lf 4630814725)) (node (lf 4362346521) (lf 711652309242986520) (lf 9003074058645175894072) (lf 4362346521)) (node (lf 499763) (lf 810743598894448686) (lf 499763) (lf 499763)) (node (lf 15101321375) (lf 1130538756467507222) (lf 15101321375) (lf 15101321375))) (node (node (lf 918820095354028164) (lf 3440987) (lf 7969885230639977381902) (lf 918820095354028164)) (node (lf 11745468587) (lf 7527046286976412385308) (lf 11745468587) (lf 11745468587)) (node (lf 106115624272048) (lf 918834387863830582) (lf 106115624272048) (lf 106115624272048)) (node (lf 13282160193960349040680) (lf 891809493645049904) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 117108257235077) (lf 878307490923020316) (lf 972867685371379744) (lf 117108257235077)) (node (lf 8781505959783715651750) (lf 783713204902936606) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 61029271330887) (lf 1008923972597448790) (lf 61029271330887) (lf 61029271330887)) (node (lf 16175177905) (lf 1130537662727225452) (lf 16175177905) (lf 16175177905))) (node (node (lf 84628054252200188107210772) (lf 819754099167117364) (lf 7231952429390097743908) (lf 84628054252200188107210772)) (node (lf 9002857885867424759956) (lf 954868679756480552) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288981) (lf 1044920335097200652) (lf 6510288981) (lf 6510288981)) (node (lf 8523800687) (lf 6493992579054663139336) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 4764803079) (lf 3506479) (lf 8560117989505461846028) (lf 4764803079)) (node (lf 99517413499013) (lf 774702707247513624) (lf 9003074076237361938520) (lf 99517413499013)) (node (lf 2056371) (lf 963865983540903982) (lf 2056371) (lf 2056371)) (node (lf 1892547) (lf 138003205521440) (lf 1892547) (lf 1892547))) (node (node (lf 86871016292486) (lf 3178857) (lf 792714901499150356) (lf 86871016292486)) (node (lf 90673421238059478307651596) (lf 7896026204447548293148) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14295801989) (lf 918839885421969472) (lf 14295801989) (lf 14295801989)) (node (lf 110016824881924623630630956) (lf 1130522266074546232) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 47832447049751) (lf 819744752982736926) (lf 1044931877552914464) (lf 47832447049751)) (node (lf 7583703081) (lf 8265060166213724373022) (lf 7583703081) (lf 7583703081)) (node (lf 14430150867) (lf 698136016694919176) (lf 14430150867) (lf 14430150867)) (node (lf 8389566549) (lf 6493884492663606050824) (lf 8389566549) (lf 8389566549))) (node (node (lf 972878684850651272) (lf 105561438314560) (lf 9076897052742051069988) (lf 972878684850651272)) (node (lf 93696104730988573316399126) (lf 116556554731560) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778333) (lf 828747553117241358) (lf 778333) (lf 778333)) (node (lf 8389533761) (lf 8560081958509419560968) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 6493929531958414721038) (lf 13356032135)) (node (lf 127005875364007) (lf 918817895189413912) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953559213) (lf 95665968349230) (lf 12953559213) (lf 12953559213)) (node (lf 15906709733) (lf 828752501791981604) (lf 15906709733) (lf 15906709733))) (node (node (lf 1224996691770441736) (lf 3441021) (lf 792716001010778134) (lf 1224996691770441736)) (node (lf 8707709976289488486564) (lf 85770363322396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564253833) (lf 1080969472141819968) (lf 14564253833) (lf 14564253833)) (node (lf 69826438324271) (lf 1098986071620747332) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 100615985488007) (lf 105564055535656) (lf 1071965570347876384) (lf 100615985488007)) (node (lf 12282405043) (lf 963857190132301854) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406084) (lf 1130511267736879112) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826975031351) (lf 8707502788712033533960) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 103914386137229) (lf 116556554731587) (lf 9076861025044543668262) (lf 103914386137229)) (node (lf 9076653869361651826838) (lf 8855247897879028072492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728667) (lf 747682760227078164) (lf 1728667) (lf 1728667)) (node (lf 3178761) (lf 8707908112678497615880) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155653) (lf 3375377) (lf 5534662810227242549260) (lf 155653)) (node (lf 990895282651873420) (lf 117658683949142) (lf 8707691961886615994416) (lf 990895282651873420)) (node (lf 31339772813337) (lf 819749698637578284) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321741) (lf 1130512368053829652) (lf 6510321741) (lf 6510321741))) (node (node (lf 9740061028098481635332) (lf 3195205) (lf 747675606019473422) (lf 9740061028098481635332)) (node (lf 8486322024707295297670) (lf 7896161310237346398232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564735) (lf 7822284277342989189172) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 1044925283906158628) (lf 15906676901) (lf 15906676901))) (node (node (lf 1204243) (lf 3408255) (lf 1071939182068498454) (lf 1204243)) (node (lf 1433647) (lf 963856090486456348) (lf 1433647) (lf 1433647)) (node (lf 15637979273) (lf 8855392030659290234956) (lf 15637979273) (lf 15637979273)) (node (lf 110621361578709332567834670) (lf 1044943975603830854) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 7895918115861830975622) (lf 116561319460904) (lf 1071975465952673824) (lf 7895918115861830975622)) (node (lf 8929043885775664726162) (lf 86869875327006) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002018649834291348) (lf 1044920334828765192) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 135805122822326) (lf 666607513789169672) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 7158066364012550996100) (lf 3440925) (lf 9076473701182937939980) (lf 7158066364012550996100)) (node (lf 18144022470681) (lf 8456732739) (lf 9076897059339120836656) (lf 18144022470681)) (node (lf 4362543129) (lf 954857687324721196) (lf 4362543129) (lf 4362543129)) (node (lf 6510338135) (lf 882790749182656534) (lf 6510338135) (lf 6510338135))) (node (node (lf 3020136461) (lf 3408207) (lf 8560036925811680657422) (lf 3020136461)) (node (lf 57727112224777) (lf 711654511353249820) (lf 57727112224777) (lf 57727112224777)) (node (lf 1581121) (lf 1080962875072053300) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 1044926383417786406) (lf 15638257863) (lf 15638257863))) (node (node (lf 83418980840616371656237074) (lf 89620399243288) (lf 8560181045397803286550) (lf 83418980840616371656237074)) (node (lf 105015240155303) (lf 86869740421150) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249124504285601153092) (lf 131949717749838) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7584194665) (lf 1062977065811017832) (lf 7584194665) (lf 7584194665))) (node (node (lf 18143619751945) (lf 94568939749420) (lf 9002758795676143108132) (lf 18143619751945)) (node (lf 134702322573477) (lf 864790088797028392) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798002144061571222) (lf 137998104789004) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 860249) (lf 747672307484590088) (lf 860249) (lf 860249)))) (node (node (node (lf 10000375941) (lf 3309863) (lf 9002749775282748817420) (lf 10000375941)) (node (lf 352291) (lf 819738698689347608) (lf 9002902928456405270596) (lf 352291)) (node (lf 1564861) (lf 819750798014988334) (lf 1564861) (lf 1564861)) (node (lf 15101321433) (lf 96760244731931) (lf 15101321433) (lf 15101321433))) (node (node (lf 1171471) (lf 3375457) (lf 9076770939857856561166) (lf 1171471)) (node (lf 8633859947400709554314) (lf 774704906270769180) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 680003) (lf 8265096208204882935862) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 1130531061630828592) (lf 16040960235) (lf 16040960235))) (node (node (lf 6641530511650192507012) (lf 1008895937198424092) (lf 1107975676205760544) (lf 6641530511650192507012)) (node (lf 1450033) (lf 810734802801426462) (lf 1450033) (lf 1450033)) (node (lf 12322920488879339945998) (lf 1080987064193646688) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679219) (lf 1099009161364930670) (lf 7852679219) (lf 7852679219))) (node (node (lf 119307280507029) (lf 1080962877555081268) (lf 7969885242734605287460) (lf 119307280507029)) (node (lf 31339772796967) (lf 112155421147176) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709622509781) (lf 1107970729880502284) (lf 123709622509781) (lf 123709622509781)) (node (lf 8523849793) (lf 8707601867903835865096) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 4764917767) (lf 3424565) (lf 8560262104693537964044) (lf 4764917767)) (node (lf 1026915284114751620) (lf 783709906368053272) (lf 9076861061328427384936) (lf 1026915284114751620)) (node (lf 1548349) (lf 8265096203806836424750) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 134150821412896) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1006739465) (lf 3309933) (lf 1098959680723746836) (lf 1006739465)) (node (lf 95119232770189) (lf 8855301932278463594524) (lf 95119232770189) (lf 95119232770189)) (node (lf 12027736550504384708614) (lf 105561438404672) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132507057627309) (lf 1130534360702631992) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 100615582834835) (lf 1080950779504255006) (lf 882806686598234144) (lf 100615582834835)) (node (lf 132504104607919) (lf 963857187447881758) (lf 132504104607919) (lf 132504104607919)) (node (lf 1744981) (lf 85221278220296) (lf 1744981) (lf 1744981)) (node (lf 134706416615636) (lf 8781280757807751200776) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1286299) (lf 1080976068271767619) (lf 9002803832771928522790) (lf 1286299)) (node (lf 135802505339063) (lf 117656200593448) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827037) (lf 1044920335231418382) (lf 1827037) (lf 1827037)) (node (lf 3162371) (lf 7969822176946659196936) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3522833) (lf 6789041407241773760524) (lf 1138821)) (node (lf 34636696838159) (lf 123153624596547) (lf 9076689893756261417008) (lf 34636696838159)) (node (lf 4362543159) (lf 864785694777147436) (lf 4362543159) (lf 4362543159)) (node (lf 8389369941) (lf 1062934734143586324) (lf 8389369941) (lf 8389369941))) (node (node (lf 1138699) (lf 3342661) (lf 1044913185855111182) (lf 1138699)) (node (lf 57727112241189) (lf 1008889887736987672) (lf 57727112241189) (lf 57727112241189)) (node (lf 4228309039) (lf 8265060178308352278580) (lf 4228309039) (lf 4228309039)) (node (lf 9003074085041038983332) (lf 1098968479434702884) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 12013707411) (lf 3539327) (lf 7305649325995941199894) (lf 12013707411)) (node (lf 61026184060967) (lf 1080949680798302236) (lf 61026184060967) (lf 61026184060967)) (node (lf 15638143113) (lf 963882478899740748) (lf 15638143113) (lf 15638143113)) (node (lf 1080995317913796782) (lf 1071965573368102982) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7896026205551422750854) (lf 13087244328) (lf 1071984262045827104) (lf 7896026205551422750854)) (node (lf 33538930286629) (lf 963864884028997672) (lf 33538930286629) (lf 33538930286629)) (node (lf 65426915254295) (lf 1071941932593037320) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913337) (lf 7969660047360073564168) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 2483101701) (lf 3359007) (lf 828739301008474124) (lf 2483101701)) (node (lf 53328528793625) (lf 6420169582758764707864) (lf 8560262128882793775160) (lf 53328528793625)) (node (lf 106115288719513) (lf 963864886713696300) (lf 106115288719513) (lf 106115288719513)) (node (lf 6376054863) (lf 1044920335768289302) (lf 6376054863) (lf 6376054863))) (node (node (lf 95118293049483) (lf 3424597) (lf 8781442890692871716878) (lf 95118293049483)) (node (lf 57728185999369) (lf 819740897712603164) (lf 57728185999369) (lf 57728185999369)) (node (lf 96716463925156082222497824) (lf 8265006136212335362102) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16040911015) (lf 1098969578946330662) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108257235091) (lf 89620666974236) (lf 9003056025554968707094) (lf 117108257235091)) (node (lf 131404458762415) (lf 8855211861385427648542) (lf 131404458762415) (lf 131404458762415)) (node (lf 130305886871749) (lf 963886876812034132) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192107241) (lf 1099005862830047336) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 48929945329673) (lf 95668451000366) (lf 7305703376888051138596) (lf 48929945329673)) (node (lf 101716973625493) (lf 864791188308672552) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 792718755963994124) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 972852292208558088) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221666949) (lf 3375405) (lf 6789194529629104635916) (lf 13221666949)) (node (lf 1400995) (lf 1008889885857480728) (lf 8707908146763358076998) (lf 1400995)) (node (lf 2056381) (lf 8855301942174068244526) (lf 2056381) (lf 2056381)) (node (lf 1892581) (lf 101165472088096) (lf 1892581) (lf 1892581))) (node (node (lf 5301854223) (lf 3514795) (lf 9003083042754686468110) (lf 5301854223)) (node (lf 26941055082509) (lf 8855220867485170778140) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728707) (lf 963870384137617462) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 1130534360165761072) (lf 1941613) (lf 1941613))) (node (node (lf 7822230220957683957892) (lf 89620667678748) (lf 1044926379994693664) (lf 7822230220957683957892)) (node (lf 3288719401) (lf 819742001921966110) (lf 3288719401) (lf 3288719401)) (node (lf 1974497) (lf 85221681618958) (lf 1974497) (lf 1974497)) (node (lf 16577880243) (lf 1108019656671526939) (lf 16577880243) (lf 16577880243))) (node (node (lf 119307280490633) (lf 100066497904694) (lf 8707836070477622345764) (lf 119307280490633)) (node (lf 65424767508503) (lf 123151745400872) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709622509721) (lf 85221680873486) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523751521) (lf 6789149491433807593480) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 11208302727) (lf 3473719) (lf 8707908114877520871436) (lf 11208302727)) (node (lf 30239724216359) (lf 7084369463003828371480) (lf 9076897092324469669996) (lf 30239724216359)) (node (lf 4094074925) (lf 8855401021365870575662) (lf 4094074925) (lf 4094074925)) (node (lf 7047258181) (lf 135248185573408) (lf 7047258181) (lf 7047258181))) (node (node (lf 3288457225) (lf 3482023) (lf 7305739396888977145876) (lf 3288457225)) (node (lf 130304007577765) (lf 7896125283639350624284) (lf 130304007577765) (lf 130304007577765)) (node (lf 1630405) (lf 954868682440998976) (lf 1630405) (lf 1630405)) (node (lf 1080994218401956012) (lf 1130512371275055172) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 118208171548823) (lf 86869874860062) (lf 1098979471933243424) (lf 118208171548823)) (node (lf 1080969475564880044) (lf 86869874950174) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 48933972254741) (lf 747682759421771784) (lf 48933972254741) (lf 48933972254741)) (node (lf 1103514964915290292) (lf 6051171642093026263048) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1286173) (lf 123156241842254) (lf 8560118003799113007142) (lf 1286173)) (node (lf 100617327796375) (lf 131949851967528) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810587) (lf 1130534357884059662) (lf 1810587) (lf 1810587)) (node (lf 3260675) (lf 9002839845076273135624) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 8707502790911056789516) (lf 1138823)) (node (lf 86441664369572614550798350) (lf 123158389571680) (lf 9076770958549554233392) (lf 86441664369572614550798350)) (node (lf 35737953542185) (lf 7896125292435443646508) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369885) (lf 1107970730417373204) (lf 8389369885) (lf 8389369885))) (node (node (lf 11476770955) (lf 3293511) (lf 6125057700878335901710) (lf 11476770955)) (node (lf 31338833174537) (lf 83571340443672) (lf 31338833174537) (lf 31338833174537)) (node (lf 8523341871) (lf 7896161325630509187124) (lf 8523341871) (lf 8523341871)) (node (lf 7047274535) (lf 828753601303609382) (lf 7047274535) (lf 7047274535))) (node (node (lf 7748434236364146507923) (lf 107212584583192) (lf 9076545764274534137878) (lf 7748434236364146507923)) (node (lf 61026049777679) (lf 783713199668396062) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 1080976069211586636) (lf 13758980235) (lf 13758980235)) (node (lf 131407344877742) (lf 1044953871208480856) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 31337759301653) (lf 783720904101576748) (lf 1108016358136594464) (lf 31337759301653)) (node (lf 93089501971846011145191444) (lf 94566456066088) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215151126) (lf 1107970729612066824) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986815065) (lf 6124994647185017716744) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 4630618117) (lf 3490079) (lf 1098955282677235724) (lf 4630618117)) (node (lf 53328528777241) (lf 8855139800492854706200) (lf 9076770962947600744504) (lf 53328528777241)) (node (lf 105565532897432) (lf 94566456721452) (lf 105565532897432) (lf 105565532897432)) (node (lf 6375989279) (lf 1098963531296833558) (lf 6375989279) (lf 6375989279))) (node (node (lf 112711552835717) (lf 3277145) (lf 8560117990604973473806) (lf 112711552835717)) (node (lf 3154485291) (lf 1008892084880736284) (lf 3154485291) (lf 3154485291)) (node (lf 869299194305118384) (lf 7822338321638029361206) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1908841) (lf 1130504673351368752) (lf 1908841) (lf 1908841))) (node (node (lf 99516339658901) (lf 810737553593761820) (lf 747687700647411744) (lf 99516339658901)) (node (lf 131404458746023) (lf 7895990176750040891422) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886822541) (lf 1080980467123880020) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194289) (lf 1071986464089030764) (lf 16175194289) (lf 16175194289))) (node (node (lf 48932092911641) (lf 1080959579020197934) (lf 8781442902787499622436) (lf 48932092911641)) (node (lf 134702322458773) (lf 100064014286888) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288983) (lf 1130512367516958732) (lf 6510288983) (lf 6510288983)) (node (lf 2056427) (lf 1098953083653980168) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1006706695) (lf 3506477) (lf 9002803818478277361676) (lf 1006706695)) (node (lf 88255274378863047984037892) (lf 7822194189957278826520) (lf 9076897071433748742214) (lf 88255274378863047984037892)) (node (lf 2056383) (lf 8265060175009817395246) (lf 2056383) (lf 2056383)) (node (lf 1876131) (lf 108862053597216) (lf 1876131) (lf 1876131))) (node (node (lf 96217938911371) (lf 3228003) (lf 6789077440436839301140) (lf 96217938911371)) (node (lf 90671650296583557193433100) (lf 7822230220953321111580) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 11953940561512599404548) (lf 1080963974449463350) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 68726792429645) (lf 1130511270958104632) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 47830836387863) (lf 774708756708950046) (lf 882802288551657504) (lf 47830836387863)) (node (lf 4362477613) (lf 864777998195752990) (lf 4362477613) (lf 4362477613)) (node (lf 7718215763) (lf 138005084799003) (lf 7718215763) (lf 7718215763)) (node (lf 7852679253) (lf 630578716770140168) (lf 7852679253) (lf 7852679253))) (node (node (lf 972861642219094152) (lf 1080969471201902627) (lf 9003056033251550101540) (lf 972861642219094152)) (node (lf 93694038668630720082395158) (lf 963886874261880872) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564368537) (lf 747682759824424974) (lf 14564368537) (lf 14564368537)) (node (lf 1024097) (lf 8707610875103090622472) (lf 1024097) (lf 1024097)))) (node (node (node (lf 13355835527) (lf 3473723) (lf 9076861010750892507148) (lf 13355835527)) (node (lf 88859811120682653817520134) (lf 8265006119719660945432) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8389107757) (lf 1008901982499110958) (lf 8389107757) (lf 8389107757)) (node (lf 7315693605) (lf 1130494776941264932) (lf 7315693605) (lf 7315693605))) (node (node (lf 3288604685) (lf 3219847) (lf 9002983966861419020308) (lf 3288604685)) (node (lf 130304812884133) (lf 918820094346887196) (lf 130304812884133) (lf 130304812884133)) (node (lf 1908935) (lf 1008911877969543232) (lf 1908935) (lf 1908935)) (node (lf 69826572574799) (lf 1062957274601717828) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 100615985488019) (lf 107214061027368) (lf 1107993268392067104) (lf 100615985488019)) (node (lf 3691421747) (lf 954849990743326750) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632852) (lf 828747552714588168) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800663) (lf 7305550239107557474312) (lf 8523800663) (lf 8523800663))) (node (node (lf 85837127663781805736280084) (lf 8456355907) (lf 8560262118987189125158) (lf 85837127663781805736280084)) (node (lf 9076653869361651925158) (lf 8855220876281263800364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826971) (lf 698140415546802196) (lf 1826971) (lf 1826971)) (node (lf 3482023) (lf 8781623031379431981064) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204363) (lf 3424537) (lf 6493920523659648335884) (lf 1204363)) (node (lf 999886538786652302) (lf 131952335110256) (lf 8781713125362212110384) (lf 999886538786652302)) (node (lf 3825639465) (lf 1008900880974069804) (lf 3825639465) (lf 3825639465)) (node (lf 14832804045) (lf 747682760361295894) (lf 14832804045) (lf 14832804045))) (node (node (lf 13624500363) (lf 3457357) (lf 9002749776382260445198) (lf 13624500363)) (node (lf 26940786647049) (lf 7084261378811794538524) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953575583) (lf 963869284625989684) (lf 12953575583) (lf 12953575583)) (node (lf 7986798631) (lf 891803996086911014) (lf 7986798631) (lf 7986798631))) (node (node (lf 46731190542357) (lf 819744752580083736) (lf 9076590800270807924758) (lf 46731190542357)) (node (lf 91277957943850287122137102) (lf 86866653413406) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 42336231399437) (lf 117656066375758) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856946225) (lf 1071975468972752984) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 48930482233367) (lf 94568939372588) (lf 7231871364596804927524) (lf 48930482233367)) (node (lf 101716973740197) (lf 1080959575597105192) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116164759) (lf 1130484879725854732) (lf 135804116164759) (lf 135804116164759)) (node (lf 958553) (lf 8781325793804024987656) (lf 958553) (lf 958553)))) (node (node (node (lf 9463472261) (lf 3309861) (lf 7969732107153134878732) (lf 9463472261)) (node (lf 6509830169) (lf 7895918115857467949080) (lf 9076861034940148318264) (lf 6509830169)) (node (lf 499755) (lf 7527091332868290822190) (lf 499755) (lf 499755)) (node (lf 14967038111) (lf 90170355646496) (lf 14967038111) (lf 14967038111))) (node (node (lf 918828891447050372) (lf 3473755) (lf 9076689875064563744782) (lf 918828891447050372)) (node (lf 11611234443) (lf 7895981168451274506268) (lf 11611234443) (lf 11611234443)) (node (lf 106115490054320) (lf 963870381587415094) (lf 106115490054320) (lf 106115490054320)) (node (lf 16175145191) (lf 1130512369932877872) (lf 16175145191) (lf 16175145191))) (node (node (lf 117110136316053) (lf 918823944650850332) (lf 1044925280483049504) (lf 117110136316053)) (node (lf 8781442908838841073806) (lf 783713205037154334) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028197523471) (lf 1008923972731666518) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175145137) (lf 1108015258624950299) (lf 16175145137) (lf 16175145137))) (node (node (lf 84628054252200188107210760) (lf 864790095440904244) (lf 7969822192339821985828) (lf 84628054252200188107210760)) (node (lf 9002839869819446395028) (lf 1008911876090232872) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287332377) (lf 1130531059214909452) (lf 53332287332377) (lf 53332287332377)) (node (lf 115457101795695841518534718) (lf 6789140484234552836104) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1543626759) (lf 3522863) (lf 9002839847275296391180) (lf 1543626759)) (node (lf 125906229502117) (lf 7084333434206809341976) (lf 9076861052532334362712) (lf 125906229502117)) (node (lf 1400987) (lf 1008901980485697582) (lf 1400987) (lf 1400987)) (node (lf 1892515) (lf 127553751547936) (lf 1892515) (lf 1892515))) (node (node (lf 95667109314694) (lf 3211625) (lf 828743699054985236) (lf 95667109314694)) (node (lf 90673421238059478307602444) (lf 8264961085922410414108) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8412670172895966150788) (lf 918839885556187200) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 110016382146554406048989228) (lf 1044936279022436408) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 84023517438318590189256710) (lf 878307491057238046) (lf 1062946276330831904) (lf 84023517438318590189256710)) (node (lf 7583834161) (lf 8855355976573503766558) (lf 7583834161) (lf 7583834161)) (node (lf 16309199059) (lf 698139315229851656) (lf 16309199059) (lf 16309199059)) (node (lf 8389566517) (lf 7305541231908302716936) (lf 8389566517) (lf 8389566517))) (node (node (lf 1269787) (lf 105564056043584) (lf 6789194543922755797030) (lf 1269787)) (node (lf 101717107957927) (lf 116556688949288) (lf 101717107957927) (lf 101717107957927)) (node (lf 761931) (lf 882790748645785614) (lf 761931) (lf 761931)) (node (lf 8389402689) (lf 8707655911099364409352) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 7305658333200028598407) (lf 3375425) (lf 7305586271203111387150) (lf 7305658333200028598407)) (node (lf 819750800901554310) (lf 918817895323631640) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12953559197) (lf 7084369478396991160372) (lf 12953559197) (lf 12953559197)) (node (lf 16443580645) (lf 882795697320525860) (lf 16443580645) (lf 16443580645))) (node (node (lf 1225005487863463944) (lf 3473789) (lf 828744798566613014) (lf 1225005487863463944)) (node (lf 8707655931444491223180) (lf 8855392004271011168284) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15637995657) (lf 105561572999232) (lf 15637995657) (lf 15637995657)) (node (lf 61030076637231) (lf 1130537660042870852) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 118208171532423) (lf 107215269134376) (lf 1098987168514752544) (lf 118208171532423)) (node (lf 12148170899) (lf 1008893186271871006) (lf 12148170899) (lf 12148170899)) (node (lf 8117540287063797563540) (lf 891797947497889800) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 135805928259798) (lf 8781289765007005958152) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 121506572181645) (lf 116561319788628) (lf 9076870032243798425638) (lf 121506572181645)) (node (lf 9076653868811560468630) (lf 810742499248603180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 1130494775867523092) (lf 2056395) (lf 2056395)) (node (lf 3211529) (lf 9003056017858387312648) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 286739) (lf 3408145) (lf 639588115048153100) (lf 286739)) (node (lf 8117414155484147122316) (lf 117656200593475) (lf 9002839867066505691184) (lf 8117414155484147122316)) (node (lf 3825655861) (lf 7822284272944942678060) (lf 3825655861) (lf 3825655861)) (node (lf 8389402717) (lf 1130522263658627092) (lf 8389402717) (lf 8389402717))) (node (node (lf 10268778631) (lf 3227973) (lf 792711602964267022) (lf 10268778631)) (node (lf 26940786663461) (lf 954846692342661144) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362592311) (lf 8265006135112823734324) (lf 4362592311) (lf 4362592311)) (node (lf 16443547845) (lf 1130531060825522212) (lf 16443547845) (lf 16443547845))) (node (node (lf 1543675923) (lf 3441023) (lf 1098960780235374614) (lf 1543675923)) (node (lf 26941189349415) (lf 963856090620674076) (lf 26941189349415) (lf 26941189349415)) (node (lf 1908953) (lf 954875279510765644) (lf 1908953) (lf 1908953)) (node (lf 132507192090799) (lf 1130531063107223622) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7896026205551489900690) (lf 123156241842216) (lf 1098997064119549984) (lf 7896026205551489900690)) (node (lf 1482805) (lf 783720896249823272) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1130531058946473992) (lf 1761367) (lf 1761367)) (node (lf 974965) (lf 6051198663690790535176) (lf 974965) (lf 974965)))) (node (node (node (lf 1089541) (lf 3473693) (lf 738667307118886924) (lf 1089541)) (node (lf 2214846493) (lf 13087260796) (lf 7305793459875714990136) (lf 2214846493)) (node (lf 3825541145) (lf 8265105209906579554348) (lf 3825541145) (lf 3825541145)) (node (lf 6510338127) (lf 891797948437413910) (lf 6510338127) (lf 6510338127))) (node (node (lf 5167620109) (lf 3457359) (lf 6789194530728616263694) (lf 5167620109)) (node (lf 31339370061833) (lf 711654511487467548) (lf 31339370061833) (lf 31339370061833)) (node (lf 35737953509409) (lf 98964503232564) (lf 35737953509409) (lf 35737953509409)) (node (lf 15638257831) (lf 1130531060959739942) (lf 15638257831) (lf 15638257831))) (node (node (lf 83418980840614172431630340) (lf 83571339976728) (lf 8560262110191096102934) (lf 83418980840614172431630340)) (node (lf 97318524477583) (lf 86869874638878) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249052438445024641036) (lf 131949851967566) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 62129722695729) (lf 1130533264412213352) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 31338296188949) (lf 94568939765804) (lf 9076545771971115532324) (lf 31338296188949)) (node (lf 134702322573461) (lf 954862082686615592) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076770979996205891734) (lf 738675560435449868) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 860217) (lf 792708304429383688) (lf 860217) (lf 860217)))) (node (node (node (lf 11074117765) (lf 3326247) (lf 6494001588452941152268) (lf 11074117765)) (node (lf 417827) (lf 864774695634141208) (lf 8707836088069808390212) (lf 417827)) (node (lf 1548467) (lf 819750798149206062) (lf 1548467) (lf 1548467)) (node (lf 15101305049) (lf 96767425511456) (lf 15101305049) (lf 15101305049))) (node (node (lf 5301723147) (lf 3408225) (lf 9003056021156922195982) (lf 5301723147)) (node (lf 1417261) (lf 7084333436405832597532) (lf 1417261) (lf 1417261)) (node (lf 1614019) (lf 954863184882860086) (lf 1614019) (lf 1614019)) (node (lf 15906726091) (lf 1062946279485440048) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822122132367603810436) (lf 1080949679992627228) (lf 792724797103849504) (lf 7822122132367603810436)) (node (lf 26941189365801) (lf 7896026205547059920926) (lf 26941189365801) (lf 26941189365801)) (node (lf 1843405) (lf 1080987064327864416) (lf 1843405) (lf 1843405)) (node (lf 16577896691) (lf 1130537662861443182) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715094462601) (lf 98966986260532) (lf 8560181053094384680996) (lf 101715094462601)) (node (lf 34638441930791) (lf 1008918473160097832) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384981) (lf 1130538755796418572) (lf 14564384981) (lf 14564384981)) (node (lf 1040497) (lf 9002749773083725561864) (lf 1040497) (lf 1040497)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 8707836057283482812428) (lf 4765048839)) (node (lf 1026919682161262724) (lf 783709906502271000) (lf 9076870068527682142312) (lf 1026919682161262724)) (node (lf 4362575925) (lf 954858786836348974) (lf 4362575925) (lf 4362575925)) (node (lf 1876069) (lf 138005084799008) (lf 1876069) (lf 1876069))) (node (node (lf 2214715405) (lf 3342701) (lf 1107966880112705556) (lf 2214715405)) (node (lf 130303739125925) (lf 864776898684125212) (lf 130303739125925) (lf 130303739125925)) (node (lf 15503909063) (lf 105561572622400) (lf 15503909063) (lf 15503909063)) (node (lf 1080994218402152652) (lf 1130537659237564472) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 118207768879251) (lf 89620801880094) (lf 972878680487821344) (lf 118207768879251)) (node (lf 132504104607917) (lf 1008893184392675358) (lf 132504104607917) (lf 132504104607917)) (node (lf 64327135158341) (lf 137997836353544) (lf 64327135158341) (lf 64327135158341)) (node (lf 134706416615604) (lf 9002641686692668473352) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1302683) (lf 1080976073842098252) (lf 9076590809066900946982) (lf 1302683)) (node (lf 101717107859607) (lf 123153624596520) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810643) (lf 1130531059349127182) (lf 1810643) (lf 1810643)) (node (lf 3187075) (lf 8560117987306438590472) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3522835) (lf 7305550241306580729868) (lf 1204357)) (node (lf 86440483642843358226989070) (lf 123158389555296) (lf 8560262124484747264048) (lf 86440483642843358226989070)) (node (lf 31339772715033) (lf 864785694911365164) (lf 31339772715033) (lf 31339772715033)) (node (lf 6241820701) (lf 1130533258775068692) (lf 6241820701) (lf 6241820701))) (node (node (lf 1006739467) (lf 3162439) (lf 1062927584633028622) (lf 1006739467)) (node (lf 31339370061863) (lf 1008889887871205400) (lf 31339370061863) (lf 31339370061863)) (node (lf 4228309023) (lf 8855355988668131672116) (lf 4228309023) (lf 4228309023)) (node (lf 1892455) (lf 1107975678689460260) (lf 1892455) (lf 1892455))) (node (node (lf 12013723795) (lf 734172511369134104) (lf 7969732112650693017622) (lf 12013723795)) (node (lf 61026184060943) (lf 1080949680932519964) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044953874094915720) (lf 1008918475039309900) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1080995317913796782) (lf 1130534361642156102) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1253401) (lf 8456044579) (lf 1099005860212703264) (lf 1253401)) (node (lf 31339638464533) (lf 1008900880973791272) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426781003799) (lf 1130534357481406472) (lf 65426781003799) (lf 65426781003799)) (node (lf 974953) (lf 8559955857719852957704) (lf 974953) (lf 974953)))) (node (node (node (lf 4630585349) (lf 3408159) (lf 972854491231813644) (lf 4630585349)) (node (lf 4362346527) (lf 7084252369413516525592) (lf 8707836081472738623544) (lf 4362346527)) (node (lf 106115288703129) (lf 1008900882853265452) (lf 106115288703129) (lf 106115288703129)) (node (lf 8523604055) (lf 1130531059885998102) (lf 8523604055) (lf 8523604055))) (node (node (lf 112710479093899) (lf 3539285) (lf 9002803819577788989454) (lf 112710479093899)) (node (lf 89462576903014139050622984) (lf 864776894657396764) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 106115691389105) (lf 8855301946572114755638) (lf 106115691389105) (lf 106115691389105)) (node (lf 16577781959) (lf 1130537658029604902) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516339626131) (lf 107212853018652) (lf 9076843001849941131286) (lf 99516339626131)) (node (lf 131403519221903) (lf 774706005648179230) (lf 131403519221903) (lf 131403519221903)) (node (lf 13758931085) (lf 963886876946251860) (lf 13758931085) (lf 13758931085)) (node (lf 16175194349) (lf 1130537662458789992) (lf 16175194349) (lf 16175194349))) (node (node (lf 48932092846101) (lf 107214061289518) (lf 7969786163542802956324) (lf 48932092846101)) (node (lf 134702591025317) (lf 963870381587218472) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348821) (lf 828747552983023628) (lf 53332287348821) (lf 53332287348821)) (node (lf 1024123) (lf 1044909887320227848) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13221798021) (lf 3391789) (lf 7969786150348663422988) (lf 13221798021)) (node (lf 1466531) (lf 1080947480969150488) (lf 9003056051943247773766) (lf 1466531)) (node (lf 1564851) (lf 864786794288775214) (lf 1564851) (lf 1564851)) (node (lf 1925349) (lf 101163324604448) (lf 1925349) (lf 1925349))) (node (node (lf 5301985295) (lf 3539297) (lf 9076870019049658892302) (lf 5301985295)) (node (lf 59926672416805) (lf 783712105525526556) (lf 59926672416805) (lf 59926672416805)) (node (lf 1613893) (lf 963870384271835190) (lf 1613893) (lf 1613893)) (node (lf 68727060930637) (lf 1130537658700693552) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7822230220957885309060) (lf 85770363232284) (lf 1098969576328445984) (lf 7822230220957885309060)) (node (lf 4362477615) (lf 819742002056183838) (lf 4362477615) (lf 4362477615)) (node (lf 16107962572) (lf 137999849668635) (lf 16107962572) (lf 16107962572)) (node (lf 16309182643) (lf 1130538762775740532) (lf 16309182643) (lf 16309182643))) (node (node (lf 119309428007061) (lf 918839882200670272) (lf 9002983975657512042532) (lf 119309428007061)) (node (lf 30239992635415) (lf 131948912164904) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384921) (lf 137998239006734) (lf 14564384921) (lf 14564384921)) (node (lf 8523751489) (lf 7231871349203642138632) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 13355786375) (lf 3359035) (lf 9003056020057410568204) (lf 13355786375)) (node (lf 56628540153895) (lf 8264961083723387158552) (lf 56628540153895) (lf 56628540153895)) (node (lf 4094074909) (lf 963865986091106350) (lf 4094074909) (lf 4094074909)) (node (lf 7047258149) (lf 138005219033120) (lf 7047258149) (lf 7047258149))) (node (node (lf 3288604687) (lf 3252619) (lf 7969822183543728963604) (lf 3288604687)) (node (lf 103915728511117) (lf 8265060165114212745244) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564253893) (lf 954868682575216704) (lf 14564253893) (lf 14564253893)) (node (lf 1067481769849749676) (lf 1130522266879852612) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 100615582834823) (lf 94568939094056) (lf 1107986671322202144) (lf 100615582834823)) (node (lf 131954281685166) (lf 7896161313535881281566) (lf 131954281685166) (lf 131954281685166)) (node (lf 64327403610133) (lf 1130494775062216712) (lf 64327403610133) (lf 64327403610133)) (node (lf 134705476960436) (lf 6124958618387998687240) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 18143888187405) (lf 131948912164931) (lf 8707691956389057855526) (lf 18143888187405)) (node (lf 135801968418967) (lf 8456732712) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827027) (lf 1098963530759962638) (lf 1827027) (lf 1827027)) (node (lf 3326211) (lf 7969885227341442498568) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204359) (lf 3162391) (lf 8781289767206029213708) (lf 1204359)) (node (lf 86441664369572064459407374) (lf 131952335093872) (lf 8707908134668730171440) (lf 86441664369572064459407374)) (node (lf 35737953542169) (lf 8265060173910305767468) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101305045) (lf 1130538756333289492) (lf 15101305045) (lf 15101305045))) (node (node (lf 13624254603) (lf 3342663) (lf 6493992582353198022670) (lf 13624254603)) (node (lf 57728185999399) (lf 711654505716105244) (lf 57728185999399) (lf 57728185999399)) (node (lf 8523341855) (lf 8265096207105371308084) (lf 8523341855) (lf 8523341855)) (node (lf 7449927751) (lf 1130504672680280102) (lf 7449927751) (lf 7449927751))) (node (node (lf 1220629) (lf 774708756306296856) (lf 6789194535126662774806) (lf 1220629)) (node (lf 91276186993368266130636814) (lf 810734797835272222) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1053954476615417994) (lf 112158642765900) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1974385) (lf 1130531064315183192) (lf 1974385) (lf 1974385))) (node (node (lf 48929945346069) (lf 810742501865848876) (lf 1108019656671526944) (lf 48929945346069)) (node (lf 93091568025198314593337380) (lf 864786790262095912) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415303) (lf 1130538755527983112) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986815033) (lf 6493929528659879837704) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 2483200005) (lf 3522847) (lf 1107962482066194444) (lf 2483200005)) (node (lf 4362346525) (lf 711652306692849688) (lf 9003056044246666379320) (lf 4362346525)) (node (lf 105565532881048) (lf 8264952088618760306734) (lf 105565532881048) (lf 105565532881048)) (node (lf 8523603999) (lf 1130537656955863062) (lf 8523603999) (lf 8523603999))) (node (node (lf 112711552966797) (lf 3359067) (lf 9002839848374808018958) (lf 112711552966797)) (node (lf 3154468875) (lf 1080949679992406044) (lf 3154468875) (lf 3154468875)) (node (lf 106115624304824) (lf 7896125297933001785398) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047274537) (lf 882802294390292528) (lf 7047274537) (lf 7047274537))) (node (node (lf 117108525703317) (lf 819744752848519196) (lf 792723697592205344) (lf 117108525703317)) (node (lf 131403384938639) (lf 8264925058224903012382) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 1080980467258097748) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177961) (lf 1130534364192292972) (lf 16175177961) (lf 16175177961))) (node (node (lf 48932092846089) (lf 95668451377198) (lf 9002803831672416895012) (lf 48932092846089)) (node (lf 6936804533563976614036) (lf 918839882200645672) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348761) (lf 972862741059141644) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389566573) (lf 1107960283042938888) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1543577607) (lf 3359023) (lf 9076590794773249785868) (lf 1543577607)) (node (lf 88255274414891845003001860) (lf 8264916047727113371672) (lf 9003056061838852423768) (lf 88255274414891845003001860)) (node (lf 1466539) (lf 918829989951537198) (lf 1466539) (lf 1466539)) (node (lf 1925351) (lf 138001997414432) (lf 1925351) (lf 1925351))) (node (node (lf 96217938911367) (lf 3309923) (lf 7969669061156398088212) (lf 96217938911367)) (node (lf 90673421238059478307651620) (lf 8264952078723155656732) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 11953940565910645915652) (lf 1080963974583681078) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68726792233005) (lf 1130512370469748792) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47832447000599) (lf 783715955963707422) (lf 891809487940616224) (lf 47832447000599)) (node (lf 7583703085) (lf 864777998329970718) (lf 7583703085) (lf 7583703085)) (node (lf 5704933395) (lf 698134917183275016) (lf 5704933395) (lf 5704933395)) (node (lf 7852679221) (lf 6051162634893771505672) (lf 7852679221) (lf 7852679221))) (node (node (lf 972878684850667668) (lf 1080969471201927232) (lf 9076843009546522525732) (lf 972878684850667668)) (node (lf 93696104730989123407855654) (lf 1008922871206674472) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272217) (lf 1130494775464869902) (lf 15101272217) (lf 15101272217)) (node (lf 1024065) (lf 9002758780282980319240) (lf 1024065) (lf 1024065)))) (node (node (node (lf 11208417415) (lf 3506491) (lf 9076897039547911536652) (lf 11208417415)) (node (lf 88859811120685952352403462) (lf 864774699660869656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8389107741) (lf 1080959576402952238) (lf 8389107741) (lf 8389107741)) (node (lf 7852564549) (lf 792723704772952100) (lf 7852564549) (lf 7852564549))) (node (node (lf 3288604681) (lf 3375485) (lf 9003056024455457079316) (lf 3288604681)) (node (lf 130303739076749) (lf 1008892084881047580) (lf 130303739076749) (lf 130303739076749)) (node (lf 1630345) (lf 1008911878103760960) (lf 1630345) (lf 1630345)) (node (lf 69826572574767) (lf 1130533261996294212) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118208171532435) (lf 98966985670696) (lf 972886377069330464) (lf 118208171532435)) (node (lf 7717953587) (lf 954849990877544478) (lf 7717953587) (lf 7717953587)) (node (lf 134704738771093) (lf 1130504670667014152) (lf 134704738771093) (lf 134704738771093)) (node (lf 8523800631) (lf 7969633025762309292040) (lf 8523800631) (lf 8523800631))) (node (node (lf 85837127663781805736280076) (lf 963886874261880867) (lf 8707908129171172032550) (lf 85837127663781805736280076)) (node (lf 9076653869361651925142) (lf 7527082324569524437036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728715) (lf 85222083526676) (lf 1728715) (lf 1728715)) (node (lf 3514795) (lf 9002983960264349253640) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335435) (lf 3473689) (lf 8559955859918876213260) (lf 1335435)) (node (lf 999903581552459926) (lf 131949851967555) (lf 9003074054247129382960) (lf 999903581552459926)) (node (lf 3825639449) (lf 94566322126892) (lf 3825639449) (lf 3825639449)) (node (lf 14832803997) (lf 792718756635082774) (lf 14832803997) (lf 14832803997))) (node (node (lf 7453250302387237781643) (lf 3490125) (lf 9076536752677232869390) (lf 7453250302387237781643)) (node (lf 57727649128485) (lf 7526983236581629083676) (lf 57727649128485) (lf 57727649128485)) (node (lf 12819292335) (lf 1008905280899776564) (lf 12819292335) (lf 12819292335)) (node (lf 6912794663) (lf 1130512369261789222) (lf 6912794663) (lf 6912794663))) (node (node (lf 46732801155093) (lf 918823944382414872) (lf 7969822184643240591382) (lf 46732801155093)) (node (lf 97318524510375) (lf 963857187447570462) (lf 97318524510375) (lf 97318524510375)) (node (lf 59929625468997) (lf 117656200593486) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584211049) (lf 1130534362850115672) (lf 7584211049) (lf 7584211049))) (node (node (lf 31337759301641) (lf 963864884028997667) (lf 7969741127546529169444) (lf 31337759301641)) (node (lf 101716973740181) (lf 95665833492520) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 698140415009931276) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852597337) (lf 9002686722688942260232) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 10000343173) (lf 3326245) (lf 8560027917512914272268) (lf 10000343173)) (node (lf 6510092321) (lf 8264852997332330070040) (lf 9076870042139403075640) (lf 6510092321)) (node (lf 516139) (lf 819750794927980590) (lf 516139) (lf 516139)) (node (lf 1843297) (lf 137999715434528) (lf 1843297) (lf 1843297))) (node (node (lf 918828892453707914) (lf 3490139) (lf 8560262105793049591822) (lf 918828892453707914)) (node (lf 15772000427) (lf 8264916049926136627228) (lf 15772000427) (lf 15772000427)) (node (lf 565315) (lf 1008906378532208694) (lf 565315) (lf 565315)) (node (lf 131957033582820) (lf 972874286937866288) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 117108525670533) (lf 918820090991370268) (lf 1062939679260966944) (lf 117108525670533)) (node (lf 8781505959783715651726) (lf 7822230222052832739358) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920488879339946054) (lf 1080981566635507798) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1085498367919587504) (lf 1108015261108060268) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 84628054252200188107194376) (lf 918833290969448500) (lf 8560118002699601379364) (lf 84628054252200188107194376)) (node (lf 9002857884217955877012) (lf 1080969471201902632) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973385241) (lf 1062934733606715404) (lf 5973385241) (lf 5973385241)) (node (lf 1040509) (lf 7231862342004387381256) (lf 1040509) (lf 1040509)))) (node (node (node (lf 2617368583) (lf 3244337) (lf 8707745985290935238668) (lf 2617368583)) (node (lf 125905692565637) (lf 783709903281045528) (lf 9076870059731589120088) (lf 125905692565637)) (node (lf 2056363) (lf 1080959575597367342) (lf 2056363) (lf 2056363)) (node (lf 1990891) (lf 138004279394336) (lf 1990891) (lf 1990891))) (node (node (lf 95668115988618) (lf 3228009) (lf 882786895388737556) (lf 95668115988618)) (node (lf 97318390292645) (lf 819740902544556060) (lf 97318390292645) (lf 97318390292645)) (node (lf 1630279) (lf 954868679756595264) (lf 1630279) (lf 1630279)) (node (lf 110016824868412175078228012) (lf 1130531062167699512) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 84023517546404981246148614) (lf 918821190502998046) (lf 1071953475719790624) (lf 84023517546404981246148614)) (node (lf 91882494649641645491191848) (lf 918821193724297246) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14430134419) (lf 1130484879457419272) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 7969624018563054534664) (lf 7852564533) (lf 7852564533))) (node (node (lf 237595) (lf 105561572532288) (lf 7969786164642314584102) (lf 237595)) (node (lf 101717107957911) (lf 1008923970718318632) (lf 101717107957911) (lf 101717107957911)) (node (lf 778315) (lf 891797947900542990) (lf 778315) (lf 778315)) (node (lf 925793) (lf 8781442887394336833544) (lf 925793) (lf 925793)))) (node (node (node (lf 1122313) (lf 3408193) (lf 7969669057857863204878) (lf 1122313)) (node (lf 1035927981531652258) (lf 963853888912998424) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12685058221) (lf 8264961099116549947444) (lf 12685058221) (lf 12685058221)) (node (lf 15638241445) (lf 891802896575283236) (lf 15638241445) (lf 15638241445))) (node (node (lf 1225005489071439884) (lf 3506557) (lf 891795194289324054) (lf 1225005489071439884)) (node (lf 8707709976289488486540) (lf 954848891231698972) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1777861) (lf 1008918473160114252) (lf 1777861) (lf 1777861)) (node (lf 69826438291503) (lf 1107993270875504708) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 118209782210711) (lf 112161125400616) (lf 1107994367903711264) (lf 118209782210711)) (node (lf 16308936883) (lf 1008893186406088734) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834406036) (lf 1130512367248523272) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 135805928259766) (lf 9002650693891923230728) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 846763051944411276) (lf 1080981565829988387) (lf 9076897053841562697766) (lf 846763051944411276)) (node (lf 1515577) (lf 7896026213243641315372) (lf 1515577) (lf 1515577)) (node (lf 1663131) (lf 792718756500865044) (lf 1663131) (lf 1663131)) (node (lf 3293449) (lf 9076861008551869251592) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457297) (lf 6051171644292049518604) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 123153624596515) (lf 9076626843361478115376) (lf 1302559)) (node (lf 35737953558569) (lf 8265006130714777223212) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321693) (lf 1044920335634071572) (lf 6510321693) (lf 6510321693))) (node (node (lf 10268778629) (lf 3260741) (lf 828740400520101902) (lf 10268778629)) (node (lf 31338833174565) (lf 8265105198911463276568) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362592303) (lf 864790092823658548) (lf 4362592303) (lf 4362592303)) (node (lf 16443547813) (lf 1062939682415673380) (lf 16443547813) (lf 16443547813))) (node (node (lf 82814444134824463330082835) (lf 3473791) (lf 1107967979624333334) (lf 82814444134824463330082835)) (node (lf 26941189349391) (lf 1008892086760243228) (lf 26941189349391) (lf 26941189349391)) (node (lf 1777801) (lf 954875279644983372) (lf 1777801) (lf 1777801)) (node (lf 132507192058031) (lf 1062958374113345606) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7896026202252887867526) (lf 131954482479144) (lf 1108004263508508704) (lf 7896026202252887867526)) (node (lf 31339638579237) (lf 864785690750451752) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426915254343) (lf 1062934733338279944) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913385) (lf 6124985639985762959368) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 872488965) (lf 3490077) (lf 747674506507845644) (lf 872488965)) (node (lf 53328528793629) (lf 5829873772398985314328) (lf 7969885253729721565240) (lf 53328528793629)) (node (lf 106115288719541) (lf 8855401020266358947884) (lf 106115288719541) (lf 106115288719541)) (node (lf 8523620447) (lf 972862741730230294) (lf 8523620447) (lf 8523620447))) (node (node (lf 5167751181) (lf 3539279) (lf 7969786151448175050766) (lf 5167751181)) (node (lf 57728186064937) (lf 774704900767809564) (lf 57728186064937) (lf 57728186064937)) (node (lf 4362543153) (lf 7822284278442500816950) (lf 4362543153) (lf 4362543153)) (node (lf 16577847527) (lf 1062940781927301158) (lf 16577847527) (lf 16577847527))) (node (node (lf 83418980840616371656237060) (lf 734173611149213724) (lf 8781623039076013375510) (lf 83418980840616371656237060)) (node (lf 131403519221927) (lf 7527046288075924013086) (lf 131403519221927) (lf 131403519221927)) (node (lf 12249124504285601153036) (lf 8456732750) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584194609) (lf 1071984265065775208) (lf 7584194609) (lf 7584194609))) (node (node (lf 48930482233365) (lf 810743601377476654) (lf 6789194542823244169252) (lf 48930482233365)) (node (lf 103916265447589) (lf 1008905279020367912) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061472918) (lf 747682759690207244) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 729145) (lf 828737101985218568) (lf 729145) (lf 729145)))) (node (node (node (lf 13221601413) (lf 3408169) (lf 8560036924712169029644) (lf 13221601413)) (node (lf 1351843) (lf 954846689523728408) (lf 9076861041537218084932) (lf 1351843)) (node (lf 1548459) (lf 7822284274044454305838) (lf 1548459) (lf 1548459)) (node (lf 123709958095064) (lf 96765278027808) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 5301723143) (lf 3473761) (lf 9076842997451894620174) (lf 5301723143)) (node (lf 26941055131685) (lf 783712102304301084) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630403) (lf 8265105215404137693238) (lf 1630403) (lf 1630403)) (node (lf 15906726059) (lf 1130533260654116912) (lf 15906726059) (lf 15906726059))) (node (node (lf 7822230220957885309074) (lf 89620667662364) (lf 828753594659684384) (lf 7822230220957885309074)) (node (lf 35737416622125) (lf 8264961087021922041886) (lf 35737416622125) (lf 35737416622125)) (node (lf 1974477) (lf 123153759043680) (lf 1974477) (lf 1974477)) (node (lf 16443662515) (lf 1108016360619688046) (lf 16443662515) (lf 16443662515))) (node (node (lf 119309428007063) (lf 98966986276916) (lf 9076689887159191650340) (lf 119309428007063)) (node (lf 31339772698647) (lf 112158508154920) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441764505) (lf 698139315632504846) (lf 119311441764505) (lf 119311441764505)) (node (lf 1040481) (lf 9076536749378697986056) (lf 1040481) (lf 1040481)))) (node (node (node (lf 9597689991) (lf 3408183) (lf 9002983962463372509196) (lf 9597689991)) (node (lf 8412526040113556504708) (lf 6715425574329711493144) (lf 9076897090125446414440) (lf 8412526040113556504708)) (node (lf 4362575917) (lf 954858786970566702) (lf 4362575917) (lf 4362575917)) (node (lf 7315726437) (lf 135247849324571) (lf 7315726437) (lf 7315726437))) (node (node (lf 3288457229) (lf 3162479) (lf 6125057704176870785044) (lf 3288457229)) (node (lf 103915728511141) (lf 918820091125661724) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430036103) (lf 8265096213702441074752) (lf 14430036103) (lf 14430036103)) (node (lf 1080994218402152620) (lf 1130538758749208632) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 87421443301511) (lf 86869740642334) (lf 1044936275599491104) (lf 87421443301511)) (node (lf 105564995961004) (lf 1080950779504345118) (lf 105564995961004) (lf 105564995961004)) (node (lf 46734814781461) (lf 738675560167014408) (lf 46734814781461) (lf 46734814781461)) (node (lf 134706416484532) (lf 9076428662987640897544) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 1269907) (lf 112158508154947) (lf 7231952430489609371686) (lf 1269907)) (node (lf 135802102669479) (lf 123153758814248) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810635) (lf 1062934733740933134) (lf 1810635) (lf 1810635)) (node (lf 3195139) (lf 8707691939896383438856) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 7969633027961332547596) (lf 1335429)) (node (lf 86441664234464075638292494) (lf 123156242088032) (lf 8707836077074692112432) (lf 86441664234464075638292494)) (node (lf 3825655849) (lf 918828887218683948) (lf 3825655849) (lf 3825655849)) (node (lf 8389369933) (lf 1130534358286712852) (lf 8389369933) (lf 8389369933))) (node (node (lf 80396297311661228071944203) (lf 3211591) (lf 1098956382188863502) (lf 80396297311661228071944203)) (node (lf 26940786663433) (lf 1080947481775046680) (lf 26940786663433) (lf 26940786663433)) (node (lf 8523341879) (lf 918833288352202804) (lf 8523341879) (lf 8523341879)) (node (lf 7449944167) (lf 792724804284579878) (lf 7449944167) (lf 7449944167))) (node (node (lf 14161207443) (lf 734173610880778264) (lf 9076536757075279380502) (lf 14161207443)) (node (lf 61026049810471) (lf 85770363699228) (lf 61026049810471) (lf 61026049810471)) (node (lf 5302231115) (lf 1008918475173527628) (lf 5302231115) (lf 5302231115)) (node (lf 131957436268718) (lf 1130537660177088582) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 18143619768341) (lf 10939777064) (lf 1108013059601661984) (lf 18143619768341)) (node (lf 64325255864341) (lf 1080958476085461032) (lf 64325255864341) (lf 64325255864341)) (node (lf 52232641372183) (lf 1098963530357309448) (lf 52232641372183) (lf 52232641372183)) (node (lf 974937) (lf 9002677715489687502856) (lf 974937) (lf 974937)))) (node (node (node (lf 1409392645) (lf 3440927) (lf 1044912086343483404) (lf 1409392645)) (node (lf 6509830175) (lf 7822122132363240767512) (lf 8781623057767711047736) (lf 6509830175)) (node (lf 105565532897460) (lf 1008900882987483180) (lf 105565532897460) (lf 105565532897460)) (node (lf 6376054815) (lf 1062934734277804054) (lf 6376054815) (lf 6376054815))) (node (node (lf 95118293049477) (lf 3424599) (lf 9076590795872761413646) (lf 95118293049477)) (node (lf 89464347826477860678582308) (lf 918820090991149084) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 106115557171377) (lf 864791192335286326) (lf 106115557171377) (lf 106115557171377)) (node (lf 16577781927) (lf 1107976778201088038) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108525670547) (lf 774708756574732316) (lf 9076861016248450646038) (lf 117108525670547)) (node (lf 96218744414351) (lf 774706005782396958) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906480269) (lf 1008922873085821012) (lf 15906480269) (lf 15906480269)) (node (lf 16175194345) (lf 1108013062084804712) (lf 16175194345) (lf 16175194345))) (node (node (lf 31338296188937) (lf 954870335063883822) (lf 8560081973902582349860) (lf 31338296188937)) (node (lf 134702591025301) (lf 1008906378532012072) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401685) (lf 1130504670935449612) (lf 5973401685) (lf 5973401685)) (node (lf 1040507) (lf 1062924286098145288) (lf 1040507) (lf 1040507)))) (node (node (node (lf 7231862348606289805445) (lf 3440941) (lf 8560081960708442816524) (lf 7231862348606289805445)) (node (lf 1351717) (lf 83571205537816) (lf 9076843028238220197958) (lf 1351717)) (node (lf 1564843) (lf 864786794422992942) (lf 1564843) (lf 1564843)) (node (lf 1990885) (lf 138001057775648) (lf 1990885) (lf 1990885))) (node (node (lf 43433863536651) (lf 3162467) (lf 9076897040647423164430) (lf 43433863536651)) (node (lf 59926672416781) (lf 7084360458003596869660) (lf 59926672416781) (lf 59926672416781)) (node (lf 55531042086981) (lf 1008906380411404342) (lf 55531042086981) (lf 55531042086981)) (node (lf 68727060930605) (lf 1107982275759226928) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1237015) (lf 89620801191966) (lf 1107976775717404704) (lf 1237015)) (node (lf 7583703087) (lf 8265006123018195828766) (lf 7583703087) (lf 7583703087)) (node (lf 1728595) (lf 96767426125872) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 5239505895649074839560) (lf 2007157) (lf 2007157))) (node (node (lf 119309428007049) (lf 105558351306816) (lf 9076770951952484466724) (lf 119309428007049)) (node (lf 34638307581975) (lf 8322138152) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272277) (lf 738675560569667598) (lf 15101272277) (lf 15101272277)) (node (lf 8523620417) (lf 7969741112153366380552) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 10134610055) (lf 3391803) (lf 8781713105571002810380) (lf 10134610055)) (node (lf 88858040197222780681601030) (lf 819738703521300504) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8389107765) (lf 963865986225324078) (lf 8389107765) (lf 8389107765)) (node (lf 7852630117) (lf 747687700647411739) (lf 7852630117) (lf 7852630117))) (node (node (lf 2214699017) (lf 3449251) (lf 8560181044298291658772) (lf 2214699017)) (node (lf 130304007577741) (lf 8855355975473992138780) (lf 130304007577741) (lf 130304007577741)) (node (lf 15637995717) (lf 963875881695756352) (lf 15637995717) (lf 15637995717)) (node (lf 1080994217999302828) (lf 1044942876092203076) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 118207768879239) (lf 107213926793256) (lf 1062957271447273504) (lf 118207768879239)) (node (lf 131954281685164) (lf 8265096195010743402526) (lf 131954281685164) (lf 131954281685164)) (node (lf 51132995510293) (lf 792718755695558664) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 6493893499862860808200) (lf 2023543) (lf 2023543))) (node (node (lf 85835946946058649289785356) (lf 10939760718) (lf 9002839861568947552294) (lf 85835946946058649289785356)) (node (lf 135801968320663) (lf 7084333445201925619756) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827019) (lf 1130537656418992142) (lf 1827019) (lf 1827019)) (node (lf 3350935) (lf 8560262102494514708488) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335431) (lf 3277079) (lf 9076437672385918910476) (lf 1335431)) (node (lf 122606218043535) (lf 131949717749827) (lf 8781695110963702595632) (lf 122606218043535)) (node (lf 4362543157) (lf 918828890305691692) (lf 4362543157) (lf 4362543157)) (node (lf 15101305037) (lf 85222217744406) (lf 15101305037) (lf 15101305037))) (node (node (lf 11476787339) (lf 3375437) (lf 6789140487533087719438) (lf 11476787339)) (node (lf 57727112241161) (lf 6346391615862070296604) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575607) (lf 954862085371232308) (lf 12953575607) (lf 12953575607)) (node (lf 7449927719) (lf 882796796832153638) (lf 7449927719) (lf 7449927719))) (node (node (lf 29139004465171) (lf 783715955561054232) (lf 7305703369191469744150) (lf 29139004465171)) (node (lf 91277957943850287122169894) (lf 864777994169024542) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679437) (lf 116556554731598) (lf 1679437) (lf 1679437)) (node (lf 62129856946281) (lf 1062968269717995608) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 18143619768329) (lf 819749701120606252) (lf 6494001601647080685604) (lf 18143619768329)) (node (lf 93091568025198314593337364) (lf 95662746484776) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415255) (lf 698136016963354636) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986683961) (lf 6789077433839769534472) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 4630683653) (lf 3178789) (lf 6125057699778824273932) (lf 4630683653)) (node (lf 6509830173) (lf 7084261376612771282968) (lf 9076843020541638803512) (lf 6509830173)) (node (lf 516157) (lf 810743598760230958) (lf 516157) (lf 516157)) (node (lf 15101321431) (lf 1107970730551590934) (lf 15101321431) (lf 15101321431))) (node (node (lf 774704907278172292) (lf 3391835) (lf 9076626824669780443150) (lf 774704907278172292)) (node (lf 7181033515) (lf 85770363011100) (lf 7181033515) (lf 7181033515)) (node (lf 106115624304816) (lf 8265060179407863906358) (lf 106115624304816) (lf 106115624304816)) (node (lf 7584161833) (lf 1130511270421233712) (lf 7584161833) (lf 7584161833))) (node (node (lf 99516071190661) (lf 864780749122306076) (lf 828752495148040224) (lf 99516071190661)) (node (lf 7010555477762724118670) (lf 8855220868584682405918) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61028197556295) (lf 116556689277012) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057856689) (lf 1099008061853302892) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 84626873552489231146975240) (lf 95668451393582) (lf 9076590807967389319204) (lf 84626873552489231146975240)) (node (lf 9002857885867424759972) (lf 105558351282216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401625) (lf 1130522263121756172) (lf 5973401625) (lf 5973401625)) (node (lf 114852565098911132447113276) (lf 6125057697579801018376) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2617319431) (lf 3457327) (lf 7969822179145682452492) (lf 2617319431)) (node (lf 88255274414894044026257412) (lf 774702707113295896) (lf 9076843038133824847960) (lf 88255274414894044026257412)) (node (lf 1466523) (lf 954858784151945262) (lf 1466523) (lf 1466523)) (node (lf 1990887) (lf 118757658394656) (lf 1990887) (lf 1990887))) (node (node (lf 783713206178758790) (lf 3342691) (lf 738671705165398036) (lf 783713206178758790)) (node (lf 90673421184014633310388236) (lf 810733703155580956) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14295867589) (lf 100064014860342) (lf 14295867589) (lf 14295867589)) (node (lf 110016824881924623630630988) (lf 972878684984377400) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 47832446984211) (lf 810737553727979550) (lf 972874282441244704) (lf 47832446984211)) (node (lf 4362477609) (lf 918821190637289502) (lf 4362477609) (lf 4362477609)) (node (lf 5839151123) (lf 1130480481410842632) (lf 5839151123) (lf 5839151123)) (node (lf 68727329415221) (lf 6124949611188743929864) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 972878684850667656) (lf 105564056027200) (lf 9076861023945032040484) (lf 972878684850667656)) (node (lf 93696104730989123407855638) (lf 1080980466318344232) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008925627905638552) (lf 792718756098211854) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 8389533793) (lf 7969786148149640167432) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 13355901063) (lf 3522875) (lf 675618011578810382) (lf 13355901063)) (node (lf 100617059360903) (lf 864774699795087384) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953559221) (lf 1080959576537169966) (lf 12953559221) (lf 12953559221)) (node (lf 6778560549) (lf 1130500274499485732) (lf 6778560549) (lf 6778560549))) (node (node (lf 10035244966473235529736) (lf 3416479) (lf 9076861015148939018260) (lf 10035244966473235529736)) (node (lf 6936768500368374268044) (lf 1080949679992717340) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638143175) (lf 1080969472007602240) (lf 15638143175) (lf 15638143175)) (node (lf 62129856700463) (lf 1130534361507938372) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118209782145171) (lf 100066497314856) (lf 1044943972181000224) (lf 118209782145171)) (node (lf 7717969971) (lf 963857189998084126) (lf 7717969971) (lf 7717969971)) (node (lf 134704470204565) (lf 882790748243132424) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986667575) (lf 8559928836122088685576) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663780156267462668) (lf 116559172304980) (lf 9003056034351061729318) (lf 85837127663780156267462668)) (node (lf 9076626847213796245654) (lf 8264952087519248678956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056403) (lf 738675560972320788) (lf 2056403) (lf 2056403)) (node (lf 3547567) (lf 9076770936559321677832) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597579) (lf 3375389) (lf 8707529812508821061644) (lf 1597579)) (node (lf 999903581552459918) (lf 131954482593904) (lf 9076861030542101807152) (lf 999903581552459918)) (node (lf 35737953443865) (lf 8265096202707324796972) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832738461) (lf 828747553654112278) (lf 14832738461) (lf 14832738461))) (node (node (lf 1155085) (lf 3539277) (lf 6494001589552452780046) (lf 1155085)) (node (lf 31338833158153) (lf 8264852999531353325596) (lf 31338833158153) (lf 31338833158153)) (node (lf 12819292319) (lf 1008905281033994292) (lf 12819292319) (lf 12819292319)) (node (lf 16040927463) (lf 972868789379727398) (lf 16040927463) (lf 16040927463))) (node (node (lf 29139004465157) (lf 89620399226904) (lf 8560117995003019984918) (lf 29139004465157)) (node (lf 97318524510351) (lf 1008893184392364062) (lf 97318524510351) (lf 97318524510351)) (node (lf 51132458639373) (lf 123153624596558) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129856913457) (lf 1130537661385048152) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 48929945346057) (lf 1008900885470511148) (lf 8560036937906308562980) (lf 48929945346057)) (node (lf 134702591025331) (lf 95665967710248) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798002144061571270) (lf 1130485979237498892) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852597305) (lf 9076473698983914684424) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 11074084997) (lf 3162407) (lf 8707601870102859120652) (lf 11074084997)) (node (lf 303139) (lf 8855148807692109463576) (lf 9076897063737167347768) (lf 303139)) (node (lf 417835) (lf 7896026214343152943150) (lf 417835) (lf 417835)) (node (lf 6510338137) (lf 91269867290656) (lf 6510338137) (lf 6510338137))) (node (node (lf 7527046286980775231620) (lf 3539291) (lf 8781623034677966864398) (lf 7527046286980775231620)) (node (lf 11745452171) (lf 8855211860285916020764) (lf 11745452171) (lf 11745452171)) (node (lf 581699) (lf 100063880265782) (lf 581699) (lf 581699)) (node (lf 7449976939) (lf 1130522265537675312) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136348821) (lf 85767142006812) (lf 1071946878649925664) (lf 117110136348821)) (node (lf 8781505959783715618958) (lf 8264952079822667284510) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322848423038629232654) (lf 1080981566769725526) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1990771) (lf 1108015258960576620) (lf 1990771) (lf 1990771))) (node (node (lf 84122774184073) (lf 954862087988478004) (lf 8707691955289546227748) (lf 84122774184073)) (node (lf 9002857885867424645268) (lf 105561438289960) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288921) (lf 1130534357749841932) (lf 6510288921) (lf 6510288921)) (node (lf 8523849841) (lf 7969732104954111623176) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 4764852231) (lf 3375413) (lf 8560181039900245147660) (lf 4764852231)) (node (lf 810742502000967812) (lf 7895990173451506008088) (lf 9076897081329353392216) (lf 810742502000967812)) (node (lf 2056347) (lf 95665833754670) (lf 2056347) (lf 2056347)) (node (lf 1925283) (lf 129752774836256) (lf 1925283) (lf 1925283))) (node (node (lf 95668115988614) (lf 3309929) (lf 972858889278324756) (lf 95668115988614)) (node (lf 97318390292621) (lf 7822284264148849655836) (lf 97318390292621) (lf 97318390292621)) (node (lf 12027664488512300269574) (lf 1008911876090347584) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132507057873069) (lf 1062950677531951160) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 84023517546408279781031942) (lf 89620801503262) (lf 1098975073886666784) (lf 84023517546408279781031942)) (node (lf 106114751783085) (lf 918821193858514974) (lf 106114751783085) (lf 106114751783085)) (node (lf 16309182611) (lf 698140414741495816) (lf 16309182611) (lf 16309182611)) (node (lf 7852433461) (lf 8559919828922833928200) (lf 7852433461) (lf 7852433461))) (node (node (lf 253979) (lf 112155421147203) (lf 8560081975002093977638) (lf 253979)) (node (lf 135802102669491) (lf 1080981565829988392) (lf 135802102669491) (lf 135802102669491)) (node (lf 1007711) (lf 1130512367651176462) (lf 1007711) (lf 1007711)) (node (lf 925761) (lf 9002803816279254106120) (lf 925761) (lf 925761)))) (node (node (node (lf 2751537159) (lf 3547567) (lf 9076473702282449567758) (lf 2751537159)) (node (lf 1035923583015338118) (lf 1008889885857792024) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12685058205) (lf 819754096549871668) (lf 12685058205) (lf 12685058205)) (node (lf 16443613413) (lf 1130512369127571492) (lf 16443613413) (lf 16443613413))) (node (node (lf 1225005489071439880) (lf 3539325) (lf 972859988789952534) (lf 1225005489071439880)) (node (lf 8707709974640019669132) (lf 954848891365916700) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1908933) (lf 112158642389068) (lf 1908933) (lf 1908933)) (node (lf 69826438094895) (lf 1130538759554515012) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 118209782145159) (lf 112163272884264) (lf 1044953867785797664) (lf 118209782145159)) (node (lf 12282388627) (lf 1080950780309930014) (lf 12282388627) (lf 12282388627)) (node (lf 9002984002601856041108) (lf 972862740790706184) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 135805928128694) (lf 9076437670186895654920) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 990878240020267148) (lf 117658683932758) (lf 7969822198936891752496) (lf 990878240020267148)) (node (lf 35737953558581) (lf 8264961094718503436332) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956932425629850) (lf 1130504671472320532) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326217) (lf 9076870015751124008968) (lf 3326217) (lf 3326217)))))))
set_option maxRecDepth 524288 in
private def p30409 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22429c5c6990b22138a3fec08307f323043fe43f787ee11341fc538980764c3298dc23f26354e1e0068009030123a60048182902f090414982712676020a1dfc8e9102d0eee1df844507754b1e03c92c68fb704d430e857c8f9f4e1c3ed87cf17d94e1e5f287c317cd4e1601d8089002602ea9c1c18921b606ac8b24189835206d486f4185831200540c25381848e011412f537f883210042098a6a919f233c86f9165032643fa467c8cf21b6068486848cf835a065487d476d8212050a3b3c76d0c9e1d9a377c01b015a233a375c6ef0c9a1baa9bec5070c8d4dee47d885191d621429bcc75b0ebe33aa9bbc2b306314dd63448266a6e7024405b53678e8a1d92860c7450d0a1d921f1c3e307be1182141c49f09420a0a85ec49d07e142c685e90b0a16b04240c150b3a6d2415c9b39058a16342c4859879d216942f685e87a90f3e430285ed0bd0f424312808c7a920214dc685887a321654dbe3d290bca6db226447b88a2a6d7126c25a5369a6d2419c3cf9062a6d31ea43d0906ca6cf1e7482d5365821205229b1c09101b54d8604880d6a61b024405d4783a53611843a583828eff1dfc32b8782947f126c25b4a33a61a08c45198225147d4c4e24c931285ff036c15d809105fd29de67a8a318f7a33ca485c7bd14ed1fa63f48a3090ef242c220887f10ed4d7e1eb935d920a21a64778868a6b71ddc3b98a6e94634d64518822514794d661148231153d04be26286891bd604bc26d53578efa1dec1f785a0a6ab0fa42d0420383c6080a0a6c14d047a08ec11b8a2c946f28dc11c822d046a289a51bd355145a089451b5355845208c454d5353812202e29a8c1e903c602e29a7c09101b148061ce8142a3ff47fc900534d84960aec011534b879209ca9a4c49909614d1e00b8662a68b1a7491fc4bf09c148ce91f879f0f3a48ca91fd23f0f52497a9a1c4bf00ca138a9a0c37908c14cfe3c5878924554cf612486ab0cc54cee38787f8a6731aac035827e907320e4476c8f30ff52176476885ca66f1ae413893358e1e2362999c88d11e21fe2998c01500360362997c2b9066d4cb63ad8759174922ae47788aaa657198c3d887490bfd4ca634f86bca64f12f4269532591e22232991d323264a452c142913aa64b0a741489132a64744d48ac828b2289094e11f8252a1a7068c0cb81af21a54c869908d5f031e356a990c1a3032e37ca1cfc39f08c14c7e7348e570f26396a98ec4bd0cd6134a98dc38d0cda00d412a40c18212051205ec0bd0016030298cc22f01f91c4624f8710a62f077c246815104214c560ef849101a2084a10ec1e504394c4e15c835f06794c462c9930f8fe220ba986ca3304522a826a2c7d10f7a35123f4c23b046e08bc513414d829a28c411a8a72829b08c411c8ae0828f051c006814c8977091c01f8687075a099225cc4bb088612e23f3c0070fd21f9a985c0950a5202ea274c07709d14a8e1af92a2903723bc40d44e9898e167435684e8a40348349008797243147fe98591ff0f2a484a985c7a90f26481a984c66d04a54c1e12483e505014c1639980dea6070924352827ea6030fbc97952ff8cf61af297ec3e90f014bee1c08460a5f30de41f950c78212061a85bd2f9218e430c3d490b6a5f34be485e879521614be63cb8793216537ae2628247009a008a408c8f31021239e47888e69bd337ac6f485fea5ef4bd446d4889918222221b6c73b06d94bd64798838a5e71d143c043ff87fe2902978c10b08c120f602483b302911fbe3f7883c813b07a404e431d86460c7423048b391d222ca977c6a90d620ce296fc24905021a94358850c90574b7c41552ed8fe620c2975c6c30e114ba63578280a5cf092414152e5821a0602971c109030149ce30c9272a5c3120410052df9202230a09ec13d025e008a96ec12b0272008a96dc2b90679080630e8200a5b3186c2bd52d7898e13a296ac4c70d6213a2962c1e325894b4e12486b105054b4623d84b6a587078c96148a192022282967c887102723a440948e191da2382966c7450ec54b2e6a186e318594b264798882a58f1ac414048a5901223123f9c7f31149213647b884c8fe31fc445752c58c3e4b0e23d8202a5832224460883aa57f11e494c52bd910623cc45840b58c3e02d295dc86311de208a95cc88311e6236a95bc1e503d2036247cc86311de23e295ac6a70e114ace15c8338a563192c3be52afa55e1e743cf9164a55f459c3d0917ea55b45ac8c287a923194aae32b865d0e114aa6325864d0e114a9e41388fca54b1a9c3be52a388f212c2950c42d24e94a7e22a8340a53b02c4101529b84960934230529985720bf294bc06f01b120863f9880701f9202647b88208feb1fd440452958a5e0be210fc0d5043d218647b8860a5270dcc1cb52918b5e15442b9528f8aa2164a946c37925170ae423e8460a51311fc099926c919f080c0ff847f0291216e1b983d6907f04ec0ec471183ca05a410e470f91e220fa06fc70f0caa1c4206ec0dd0026037a3fbc7f710b51f963f288cf0c914a1e0b681d6a50b0c64941c90710af23ac42b485592022152940c109004549fe0f2821ea4fb019c06c527b90f649e6480882aa4ef2424419c8cb106549d623b84b0816b078c05a92738902080a413c7f5104d49c60ee80a303ea03f4937c82111ee2012100c1e3026a0802936c1e30401) (ReplayFast.packedGroup 6 0x954129827104e611ac1c482b309161fac43383d6a84b015c14b9408a7a71c3c984937500365092984c69d00ca1c3c9e98270a5cf0cd435592e6a39f0cd4984510da21a16248e7455f8abe1d2c089540780c6501a980c6af2601510e21584b0a8830de41da543f8d5e09faa1ec2c10cc550ee104859116c54e8e9d1805ea87315dc26d51c78caa1b92885d1c722154e2e353938aa86f17b42bd5435a5524ca2a19c69f25d550c630f93f8a85f1cc4994542d87ba061aa15c3af0af150a635492d6a84f18542bd54258782061aa11c675281950860aa84e2a83f19ac44153f988f649b29f7c49b0431473e2c891cea21b44342c3910ea7db15ac9d753e78d424fca9edd3a309c5471e2c4858b238d4ec631c821a8a27144c04e4e7f9cfa39fc2ff53afa73e19ac01b88db259250329d0c05d06121a4c138539f8cd61ae29c7d39f26e94e2e955877aa6b3127c9abc63924fd4cfe30c81fea66f0c9c984c6ab04fd001e4098006a55f06549ed52ad8d5e4d5a94ec063271d205e02b8816a4e311c493848838d26220a900c667266d240634a93ae825f013409748f7a55e4ab2478c03b011123be033808891d707349d048d78e364fe246ac0572761234e33c93ca919712fc9c548c980ca4fb2460c10b240122fe3c3933e917708fc98448b984764d620c4c1af031107ce0ee81f2841b077c106421383be084a43fc61f25391ede3d687b684af08fc12b4255847e09520fac1dd03e907de0ee81f683df07740f741f183ba07c2268c4bd09a108560ef82148423077c108420f83be083a13ac24104e909be120826e89c712fc2714271848209c210fc4a1043d1eee3d787ba89bf12fc26f410790fe041a41ac87f106920a643f8828901721fc405489d9196232243cc8cb11391fb643c87ec8fff21e43ff48939182224a047c8eb011d226e475889a909323ac424480791d6201a431c8ef10c521be47b886e8fd723dc3f5489991ee2262438c90110e1219648088648fc723c43f1464991ae192245bc8d50c9122d646986488bc322fc2f0487591721782439c8bb0bc121c645a85e090df22dc2f0444190ea1102406c8710881200643984408fd721bc2204107901a041a047c801011d001e3f580068fc71f8c00347ed8fda001a9dac1e327cd017e02f93eea6eb01949da428384920a0a9a2c24726e94c6e0329344a62b18cc98a530785424c6a951c499254549ce03a93068a2b078c939411383ce044a161c24b058509fe124827e84fb092413e44c9899214520fec1e303f907fe0f181fe840b078c1024267848e099a132c24704c90986123826084c7091c131427b849209ea26dc4c509b50e0e12683828ac3132c2b0425f848e097a10dc1e5043508860f282208433079410c43ef80ea0fba9d9c07527651b1e12586c6a7ab01c49ea52d380f24b4aa0ec5590b3d22f60b08022860301ac124832504fd0bee17d844706010cc62f08441066222f2a0dc03727214ce60a1928d803602da441c29111050cce24e928c8663232c43a428180d6092499c86ab06620ccc14053fd80d64f12422c87910894cde15393fca66b17942cf4281850223ce1ed8460911b019ca0d48838482220a26ac06909a9220e185871f266d15be99a86b88acf1ca435c44e1830e006c06d44d5830e003404444d3806e12fc46d88d911e623c4441888d09a6135427184e10ade159c315850f115f17844578592a8370224974c00b01b50fbe12483ef25d150663f3888ea82f09241f386af04f95056124828104fe0f6c18e46ef8c3e1bba9e2c249278922a647b88a8a72312f43359390a80f12fca0352f38d5e0f9c9795413864a4d8aa08c07925a9503e2b8940d897a13529e7c71d0d7109ce12082728d8f1b1c9e753af84824fbc18993aea8171a9c9e054038492500aa04c0290356020aa03c58909c54e561209394a58f09241f392c6a80b1784457c8af11de22e2a01c3e5258d500603992d6a7ff19ac347871f0d714f1635793c48d8b1b142ff53fd8e4a1ae29fdc8ed01054fe616786710a421b6a436c90110da11029fbc105032a15ac01b8124a763090414793b0a7eb0c7c06e53f38e8a1dea9f8c6790d861cac37453ef8d2a14ec91f53ed878e4ed29f5c249258d160e01e80888aff15fc2f28582a7d311e417b53e78c3a07fa9f2c64d0e194f8e33d93e18d421af29efc455066d4f7624b83f1088a12c29edc0370ad6041426a815d27b3220440ac8f110294f5e18f846087530ea41ce84608db71afc36d53d5864a4c0a32cc6590cb6008a9e9c30301b54e7e9cf8892a7a319ec96653cf863e0b8404b82c2a79b01649d653cb8e6e1af2468c8f311a219229e4c24905014d2e33c86bc8d37090402b869b26954f1e36186e8a78b0f9c14053c3897a00b426a53c18d861c329dfc72b0d3e1c32975c72b25d54e4e9c986e4a77b202441653bb85821182476c8ed11054ee60fc814aa76f00b42d353b584821a7413953b38d4a4c1a9d8c30904e14ebe449939f04e14eb625f86990b0e138a9d5c32726054ea62c2877ea74f0bb49d2c2df08c14e8e964888ea74315d41d78148a73f2304421539d8cba1c2a9cdc65d0e254e66176939783f24dca9cac30b04e14e4e32e87628b4f12f433a856909a916962d285ed0b4d4e462b584d4a71b12f4031859127164e340ae538f897e138c0ad938d877e)) (q (ReplayFast.packedGroup 6 0x1a3ca4583f905e2237c90f871f273e134a0add3d721ee01141239309025e494426382ed24c6522ca298ffd012201cc0118103269e081ca2792d501061fe4387881511d616140ba815b225d4b56a298ffd00aa015c89791f902ea4b52a27d453294a3ff29ebc12f24a252449eb90c891d701cca298ffd01b64b5c18186b111d54f5e02284c7048e01cc04880230216514c7fe8f411e7a4d3c06d84a1232203d490f939927ad0bc6a298ffd00a60114176926324d21fe438782f123f2512e1899446a61304bc92894531ffa00b4269c4eb248d0b8e1718460825f514c7fe805924d20bb4931868f29163cec79f812f004a011c021924721ee19ac98486b9275e237c2b583f909a60644041530985da512c93148eba88e47e2097d4531ffa04bca4742f185da498c7a08f3d05d2098c1788687289e48ea097d26905da498c34794531ffa02448c888eb261200ac016802923ae491c87b852d26a613f4097925b00de501c8975309a4d2514c7fe805905da498c347919111d648fc29c853709c6027ca458f3b1e7e4c2487b81a301061fec96492f52962491c2969353261a0b1424088bb24da475c30e868909b54c2693482ed24c61a3ca298ffd00b2464447584e3247e14e429b8091013e522c79d8f3f2612496c27e924729624b2446d94b38e3a4e7aa58c66b29514c26a298ffd00b249a417692630d1e522c0d89407010644bc3fc83f900de042446f80db261247e412483250046487c262871f273e491aa57c79d24b5512627e924691d7514c7fe805924d20bb4931868f2916225444987ff11be512404181af032e068c0d8923b225e43dc92d810911d649ac33493cea8930bb493194531ffa00ac016802923ae491c87b86890a5a136c27e857728910bb6a298ffd05da487c07a9190a95719dc99382530a2e0b1498654a9a81a4c9c30485512947149c44d8872a72b1a5c9ca54a18cfa52561d58264a91b19dc993547fa94241ca176c2ed28c3528c83952df86f20fd2176d4531ffa0bb4012802b291a475a176d4a9292a522ca298ffd28c247e417687f901050bb6934869725be48ec39d949529161c3ca3f8271225e0c0c189836921920ba4176806f05fd5186a549495291649a4a298ffd27aa432404187f9264a017ca305495a8a63ff402b805323f24f5486452dfa952522ca298ffd0a0a496c96f8025008e0114021924723ae43dc33b947111161ffc041805928c14b7e39d850524b652a4a45926928a63ff496f90f7005252ac52684ff09e6491c928856b00b21a5452380830afe1fe433d870f264a1af491f86a50dee5252a55d2df28a63ff487b80290a0a52a4a45926903a613cc9d9925123f20164480808321921fe4048806f26114e962b5946aa5bf1cec282925b2952522ca298ffd25be52ac0e08133274a44bc12f94aea957293452787bf14a14e96a298ffd05d2475c015850524b60704a55912ea5bf4644282925b2952522ca298ffd274a070489792df05d252be8eb802b295552b634b8270a957514c7fe80552952522c93484f324a21a540419333280d4b7e39d8505294e0da49b980b7017a12b42158013012614b496f8340a74b514c7fe8f411e7a28a446080e9046a4324522939926e612b49d254a9a8a63ff4282925b03624642a4ac27123f1522ea298ffd1e823cf4a458009292a498ca519073008a475c144829b053e47e490f923b0d4a505425782ed294f1cec1b754a583464642a51d4531ffa52860779190a92b002400594531ffa0a5c15482a323f2487c8eb804520e6514c7fe80e321920c9406d540fa81e49aaa45d48b292a41caa4fd49d282a192c132826307360b7418e846107c209eaa4ec2e7074e097aa4dc6b104fd5256a298ffd1e823cf407190c9292a498c14b82ab05520a8c8fc923b243e475c038832504f609fc1ed83e10c96099413183a729330b742305495a8a63ff47a08f3d292a487c9ea91f905120a4c8eb923b0cfa099413182e705ba0e6c230836d865212b41b65495a8a63ff47a08f3d051e0a6c8fc91d700e2519aa45d4531ffa522c8eb828923f20a6c90f82a3292a498aa47d48f2191525e0cb9190a92b4f54a49d0c92923514c7fe948f81d24642a45d4531ffa524491d948b23f20a5c147948ea923514c7fe82a50556523e90f9263291b0ba4a3b548ba8a63ff47a08f3d05e2487c15492630cfa09941d6926b0a0a1e6c92d42f185e20ba413193810c9619341cd9415063a004c13e82c307c21182178c3a705e1522646c8566a90f0f1c5215485807e098aa41d32725721ae2a40c06701224c22018c0310596094a1c6c037071a0952a3fc061078e09caa3ec573115722ac43a547b8d0e0992a3cc5e30b4551de33e8262a893512492d5475a5ea236c35c547391161fbc12a54718ad65032a37c069011151b614e946a85e30bc412f546b8cee094ca34d2c12819519e352867d28cb4f2413f82650666098aa31c68904c951862799250a8bf1a24131541985d2098a017c105011a00bca0c545d80d207140445419897e5064a03545b807e097a003c037097a041400393f6a8ab01ac0445453a8aa514aa2cc79924d5515e03481bf011151563d1850924c502860509326a8a7141c92d54518f4a48eaa27c79f24d55136099847f0c3e49b2a25c71d24d151263ce926aa88f1a4c14b8270a88b1fec3fc92f50e1e) (ReplayFast.packedGroup 6 0xcea9dac1352769538623f94e0a9f70acc16c54f98c324a22a7bc6ff06314a1637f92850f7553d61b98405019252f2a79c84b10aa0c52a78c42b097153be357827ca9db04a4089c55d022553ae24c8368a9d311ec87b54db8c6a12543bc94daa9cf11dc21684b4a9cb01c413d54e390c60e52a70c13303f91fde34182628a870c643fb8542858f0b1c1c954df8e963ff2a6ec4770969536e0ac92778f7649dc10a42d590da212c16a54d5a9aa0c62a6cc07504f552d63418260900309ac24681df101a200443488572969535e3f5886707a553564198858a54f09ac18a48f991f20e520fbd4cd254e07da973c61525cd534e1b984050729534623d84b4a99f12641b184b6a99b1b5430787b6a997143c29354c98aa216bc2c954c784ee42f2a62c6e10dbe198aa21c4972885530e21684b8a9830d9425c54bf8c3214549368043015604a401154bd891a18bc0ac8777042a0f5ca5dc869105d52e6355827ca3bf0a248ef54b78c6e191a456c829115952d61e98209062952be17e94a985ee1a0c13254a582660ee2a09c47906be504aa50c5590b41525e13583d4a927045493654918c6e172c323548f8a1e150aa45c071004548ee327923aa8ff0ebc3b35461a5da150a451c497096d21de31c8710862f0dcc135880110ae0c5a437c7af0ef20dcc43b458d81a218cc3d786ff0a86228c45387f310de20d448382150b1a1eeaa2cc7750f75514e08c81f2a8a32f3437f8b9aa89f113c17c5449827e49b2a11c6d5161521de43b87baa827126425b540f8f7a344a9fdc61927f14ee62f68646a66705541eb52e78c6e4b9a98cc12103ed4b9e2e18646a5031a9413e47f78fee229a93ac89b104949ae3438260949b2ad452682231641498e5bf925b8f7a2e0247dc8fb1136149a928c8091031491e33f876524771974372521f892e109c93a51f98092097a8ebc67d04c1464630c92c2a25f186410150f7892e10ac25a4511814e03241a4821326320f3e4038830859312744798340847f015c34e80832666138a018c6770061055e021814b03c607ec2ff408f847e12fc3fd87f925ea1c3c992825326ea48fc27182c9058e0f3c1e6815710021f9c288808ea19301bc94050738d3a09c27fec10b070520f603892e689df15d441e44d38632215c400412f808602ea050c12f2926134ca298ffd0142475c01591cf23f2015ca4584f309d613c4931924724b63cec87b84ef06060cb4a23921f108203c496492f520e6010ca5544efa926134c03994531ffa036c048947e89a7494486494531ffa02848eb802b2916464441b8253058a2364897812f2926473c8fc869d0a0a498c27784d30d7146468979251025e524c8e791f90d3a514c7fe805729161c3c13883030a0a498c27780dea25f496c928940f025e514c7fe80a123ae00ac34f872f09fe491c89788810b4e4bfc935512f825e524c8e791f90d3a514c7fe805729161c3c9928271280e4644181912f01de01bc9b19072a19302848eb86770cda491c27f926289df02848eb866d28a63ff4015812f2926473c8fc805729161c5439986b9243e236c46c92f50e1e094c1a4944689a70d5490f832d06d10286050925109e2134c87b8f4124d6514c7fe812f2926473c8fc80570142494427794af24c513be024948b28a63ff427784f72942491c92d923b1e7f00b40da84eda7f6169a269c0a124a213b492384d309e6498a269d4531ffa04bca4991cf23f2015ca4584d31e7700a4a0488ed272113b60509251009a1a2427784ed04ca498c92d879d24d60eb49dc923a81430284a099262948315c4a1140a1a8a63ff40979493239e47e402b948b1e76514405090f700923d041d5926b04ca19a43449247005a020c3fd879d2592496ca0681cd0ebe2902050d4511e7604bca4991cf23f21a74a298ffd00ae522c01480830ff61fe43878271060602841d694588143514c7fe802925924324050949325d2099279dcf3b289e43da79dcf4128b10286a298ffd292601bc89794970141163e3f98872814304bca4991cf23f201cc928869d28a63ff402b948b00de44bca0992632892210c138830326ea037410380a1000600b494e92470b1213f492d40a1a8a63ff434e84bf00ae0904a458f3b1e7e020c3fd87f925924c9498d940709c6496c2c7815709fa1f9c92385110cd60284a545449a916514c7fe83f91126020ca03802d2892496aa09c67d025e1cbc99451cf80e2473a9cec6572739503e3d19262a7af00a4a3853cf808a098a9dcc7a909da496a9cbc04929414c2631d927ea60f19ec99452d58e8e0e0a934c0432771432633286890d0e503c9234f4180921a1c1d9826491d71ca49cf48158cda00c21f5c689009a136a178c02d01050bb6192836882b70eb4132412fa8c2514c7fe812f24a20bc402a8057225e47e4a01812f24a2514c7fe82f100ae47e4358805321920154897805105da498c0ad91d70cda4c24934868f29163d0479e923b102a487c38f93eb04fe1ae424e83eb065e236c23092f511764c1c16290f700864e5a40ad4531ffa0bc402990c900ae47e4028941285e30bc4176926302b6475c336930924d21a3ca4594531ffa020c1fc88df279d0bc6097925128a63ff48c881b109a5056e09792512916514c7fe93d721ee056c864805305e25024269c4f124b50bc60ad90c9025e494493482ed24c6))) (q (q (ReplayFast.packedGroup 6 0x354474384f31e460a8c0138ef30cee00e422f85fd03ce17cc2fc87fb25924bd4a06932704aa22ec2b1838502ae029c6de4f339aa23a1c2798f23054613c478b80271de63cec6f5c05100a654a26a8cd51007e361c022955b1b7935466f58f411aa23c8c2828f171bd6009c2fc85eb0af619f413283ad1dbe1e5c9668f3c9bd7354479185091b0e13cc78380271de6141478b867d03c607a479b93b711024c949e68f3d0d421af439d8547017225426a8cd511b0e141c78b95671aa2361c2838f1709764bca6a8c0271de619ac359824703ce078c0f4802d1aa23c1c26384f12aae008c78b949b00a201dc79d8e2f1c16067c04187fb259250349db85632a7a3cda6a8c0271de600b403e86b309ba14346a8949b05520aac7628edf2a96382c6f58f3302b63cdc5208881264a017c6d88de682b71a1c0ad4deb804e3bcc99b86ab064e01d413e94171c5e0f04050810503224e326a8c691004e3bcc335955b00b2009c779802d03c607a40f28dbd1aa2379c05c92b70a2e01c499380dd1d4e220418195629aa336f40f181e901d6553a013d56509d63c1c2808d8700b213fc791869109fa3c5c0f385f30bd617e40f48d511d0e37ac0268689288a382c013949b055601c403a8edf1bce38bc2d0815b0b1200bc79b857d0ada27d2013c5011b0e13f478b94451c1606ac6a88e870d1201340f481e71bd6009c2758f0700b213fc791869103ca020c3fc870f264a54fca03879d0b0a38bc79b80751d4e4dd41e0815b03b20612a22cd511d0e013427e8f1709fe3c8c0f381e30f3a3cdc2bb953c9aa314046c380271aa2382c02585011b0e009c27f8f2309fa3c5ca2295678f3a3cdaa22cd511c1613fc79184fd1e2e079c0f1857702960ebc979c7a91dbd35462808d8709fe3c8c151866d09d63c1c02c869109fa3c5c6a881db28121fe43ce87a90f264c9479b8edf1e7a54fca038585288a4bcc7535565aabe36f2ab1c70f04e1558649880a31325557e023852d26a1557622d844903c607a405c80bd008a0be2aadc0ef1cbd55661a08368aaaf079c0f4824900f2008aaa8c03b0171553e76282e9016d54ae35186bc9b630c946d8552380e60362a8dc6350425526e75382971e45038600480e0a723199c14b86b89b6307a40f2807101c136660ac87791c6d260603c949a92df391472d82911c7d08fe0cf8589047d25464a8865112de36ac07780e51ade019c6eb496f81ea03cc0768d5500ce365a4a8c6511c8a368407380f11b96019c6b14651aa4614043284031807219dcaab8030925b05440518d9c8ca35564a95845b08921944123824905ee54444b6892d05964adc1248da708a2541c6cb830912e124b60f1892b048e028c6d24651aa4654ac328803f12a224b40798da4925b548c328844908b600fc17b892d12a2260401e952b12de0b2c6cc496f92a224b4224845b2a46194401f82f7007a54ac0f1896f010e36c42f585f90a0e15ec6da81a70ad6291a4c0c1e303ca2c441128aa692df0b2caa74951aa46194401e80252ab654ac4a88da11ca237d440a883b11124e442838e5692a300fc71d492daa46194401f955b2a560a746d28e3b01e654aa328d55b2ab2548ca9581e703c607a40f280230ca224b4153829d052202241ab895112de24e4112895a92df196422484512542510c13293c92a21254632c8e3b1c7e392c1328429279124b6328896f04ca548ca958451011224b44c3835b2aa124b60f2895103c624b42a3897f256e260405280cb1b2d25be0f2895103c624b422d844905ee25bc051951aaab755646dc952b256e039c6f155598a12548aaabd2c1264d55560528b88aa2b00fca8a55539c760a6472553bf8d864efaa8bc45b08a2545aaa8d2a112f525be0f381e912da25bc011554f83da2a9aaa6d2b71bd1552e0f381e300920eac0e68142aa2f0ce4a8b55498d4a1af2aa3c72d2781551695b8336aa87014c2788de0aa47548c95b952b01d603c46cb5523aa56548c6aa554180ca220a40ac29d102954fe02c84e2aa7b0ecc0a5553b8d864cf2a9cc28b1ce954de26284c70a1950ae0f381e30bd617e40a2942b028554d62d192d6aa5736ac72292b72a5554ce335866d1d6a013473a552f80b20a7ca975531852654be0da8082aa5b25b4051892a8cb3079c0f48658aa5703946eb5529a56e379aa93d2b71b8d548e95b80e71ab137766ee95231d3554960f481e52a470cd4070552183da396a471c8e311124c9aa8fd51f009a01046b3551f9aee00fc73d551d83ce07940c681a9032239e470c83e50301546e1128da0aa33546418683091d5154662fe85f30bd617e46e9830b1bd1545e0f481e501c154560f381e904c6091c3288022aa27544c142829b1ad5544e738828f1acd5446a88829d052239c2a88ce83050a3a8aa87c29d28eb51d445d4a9b82a6083a11ec23d153554361d68260aa1702a40fa44cb8996131c2d055098d0219fc2bc55078496092419b55058c0e514a0bac17502f6008aa81c5590b8a15eaa80c351010204020bec49f0c7605f410e54ff8cae192c3b448cd8c0e08dca7e480b893e05a410c416b8c7605ac10e443b893e05e410c42db9016233216bc2db08760b5aa7ec471014607d254dc237045e2a6a9e3c72d278d53ee2a885b10ae523ee30788fb29994746233834729f50cfe7e191d1052e468219dc33f089e) (ReplayFast.packedGroup 6 0x88e6b982231b0525be01782ed049e1a0c6de82eb009201140128261070a25bca8f8d731ab635546c18d7f035a506c2b588871026049c0f68d6292df25bc15587a31dad25be78987a71db516a62d48d831ad60a546b9495b92b6359c6b582871ae5234e0f181e911a524e675482891d1119664b786591b0524a66f182a31b9d0bb601782ed1ac60bb4494868305d624e4282950d1cb61e6473149398a0a392c1558e5a8b5316a449c492985da1414494495b92b60a7c1498e7092b73a4c1448e78925338ec1518e5a85db0bb44ad8929001201c45638a2e9253256c1768505146e24a46a882a301d2378a6a8c0e91b9d2db676d82a31cf101461558050945f03a40778d9692531ce4494495b85da141439c896f12530bac1b7892912b525be4b78ea305123a0a4b7c297054639c249ccedb052e3a4a494c2eb06de1a0c130842d0dd6151474342ed89fa141439c802f03ce078c2f585f903ca360c6bb82ed1ad60a541458d731ace1a0c6de82eb2a965434022800904c20dbc6ad85811b1e3554213842d03da15c40c09321145d0bb6282802f1b061ce417682231ace35cc49c800900e22b1c494493989fa35dc01c84f11af6079c0f28a37266e4f146ac8d8b1b26017c29d888f2592523428b854d0baa17240c1943b1abd0bb639c802f1b7a0bac02282ed125335540728d588cb335ac1458d668b530aac1498ea284470a841558d6680a3360c14f8e82805f24a40288df5005e088c32c85091271088e111896f0b5128de0f481e5064a035a4b7c451089200bc25a45a980d609240f381e303d2079451b85a9010e008a4adc451089212d2494c02f03d20794494927d1bb124a6111802f00a2078c0f480e51b5a00ec469c2ef016d01460288009158e2542180c68305ea098a028c65100760c040f381e911a6008c124850900a1234e1118451005e112425885a983c60794494428d8d4a234a111c5a9044638fc35288d3044638fc035802f1c8a19441809552844700bc725828d050e088a49cce83050e3a8a32cc65905420a5473846599cf20a2c74945a9805e392c72d82a1054e088e71d8df51c8900be01785a9044625bc12493c5039e079c0f181e903ca021c32c8023279210ac98f89299272256c11a8928927308941168938958f14bc9a8496f88b611440f286a504fe50cc4698951269e0cf2111c4f50b524adc2d4802f044619e404386592796196433c81e303d2361c32842238b5200bc0e281cf0392063411180870a0225bc6de83010ca125be2fe85f30bd617e44b78e191b9e3a0c73f8df71d0239c408282090b121a4c94e496f8bf217ac2bd85f30b42397c717896f1d46386c74d8df90d2204141048589253925be0f28e0b1bce0a2c6f58e2b0ad608242c48b6c8b530214017422392de36ac6fa8e3a805f116c22885eb0bf200bc11185a900ce01ac0368069066e386c70e8dc91c4a0a4414283091c563864a199397097638c42818df31c66160429d8e230ae2315a2d4c22311e21942180c2f52a29088e01781e703ca37d41118e1900d2060c0c083e90be617e427a85070b3d088e6a88301005e116c0f1845103ca019c035806d00d2372470d8e25051638aca198e3106820c4c29d8b3114ba088c56343019aa200bc0f185f30bf2079428483011b3a16a41f484f50b3e17243f445a98be617e4715828b1c364f142d484f90b4536760f385f30bf207940c08e2b0516386c9e293eb0b510c0647881e703ca060c7158d9d0516386c180827b064a3942180ce570602394272bc1e903ca09e406b8e5181ca37226a8cdf5005e079c0f28e1700d2060c0c083e907ca38ec6a88daa9beb00fc6de4d518be617e427d850b0b3d00be017803d008213d42838d5103ca17ac2f9937d03c61fa26a8c5f30bf2053c2d085eb0af6394c72b8e511aa237d2743c1e303ca1fa272fcde30516374a717cf1305163a7a6d5ce3f0516396a6c3c6bd26a21b8c05b4051aa223b04a9c8e8e805f14040a785f30bd617e404485070a1213d4028806700d61684a15857b1b0e38bc3418dbd04c60bd40178eef1c0e3c0c6a88f12805f090434982911bae36ac75e8eb9005e37f2717c5f90bd615ec2f9814f0b42379c6f58e0b1aa23a041458f129c173c0c1458e7c9bd739ec1458eee9bcf381c1458df69b7b0bac3fb4d878bf217ac2bd85f3029e168474f8e9b1d2e37e46a8c5890ad6065454140279b7a361c27a8f070a123c8c34885071e2e079c0f2802711024c94a0387931c5e3cf43d480691dbe0fa40e28180804f36f46c385091e46141c78b80271de6354474386770072079c0f1940d28e2158c705803d028a07249794dbd9b7a3c1c02c80271de63544743803903c607946f38f170a0a3c8c1518deb01063cdc45c8e5e9e6f06340f181e50a96397c5198ec5846208a4753c7d1154537ae6a88e871bce3c5c2828f230546009c779867700721fec96492f5281a09542b183850ebe1d9c79b4de79b7a3c1c02c807d004e3bcc6a88e87007216ac286938d1c5e067ca0b808305120a6c7538ec527aa37ac6f3541780fa36f401385ab0a1a3c1c7798d511d0e19dc01c87fb0ff24b2499293b7281a4f3479b856327a23cf29c6cdeb1bce3cce03792b69bd703a472f48ed91da50226dec0271de63544743803909e213cc78b8f23054637ac6de80830362397a6decf331c16)) (q (ReplayFast.packedGroup 6 0x203e0a88e168acf13c428385668ffb002401d8650817f00e405f47e380ca24022b3c505011a35ec6c18691011a25446b784fd0ace35da386ca41072251ca2b3c66b004e14bc00381e3158e02f402282c51ace196497a88db0acd196601c867704a514ce37180b8811b0234180c30112a10e36038934e803300649a340bfa64e4b04129408d8a6602341c68eb8811b00242998027017e001c02c808d28663a3c76495171202375a299c009017e116c22885330d4a1964386833d04fd0a3614681a90ffa20ea386c0090d0319440f2934e8cb302fc29986a525d6009a299c533004e02fca1980092a2e03ac6e94533871a002405f8007004e09a402b86592866545ca8c85330ff21c3c9ca82710d3a3c2a299c0090ca2010c012808301d614cc0d58de08cb3141405f438d89e602fa146c6770719076e1238045004502fe05f8ec101ea396a05fc951004e02fc146802d005613ac0ed428d92a202fc14685fd09d64adc75a80eb1bb517f61768026851b2544013828d05db0024563428d851a02fc17680270aef116c2289545005d0bb6146866b017e254400382ed1d1e015c18080431bfa3cec2788ebc86032b1c01342eda56e03ac6e982ed00ae220a146c0bf098e254403c955700860c04075828d2a4d0c0603c92b71bae03a4722428d8aee131caab804500f219ac00380eb05da0c04347871f11b6237c9d792f507f215ac1468083256e550a2bbc4c72aae011402180792a4a14cc003802703c614bc27880bd058a15dc02980eb1e763af22bbcdcf274a3782299cdfd01d6371a180d2b705da4ffc6eb42ed8bfa17cc2f585f92a990a36a8e811d04a9076e1058e7a817f254417681db051a0094016802b0052009c0f181e90a5e02fc17a8e7b1bee1a0426d84fd0aee25bc740428d804e2b1c01383010a5e0a32180c0450086002400382c506024bd445d80f51c750c0618081e703ca1fec447808301d603d40c68e530d22138c2c292b70306371c0c88dc8860307a40f2805900ae014c6ee428d83c602f20edceb900b2009c0f181e9051a001c01381e303d2076c05c80b70a2e14cc16282f51d6a4c7473a888b0fde22ea0edc6911a9e027c00381db03c6011c02295331d6a39d418080bd058a22ec41b883b264a222491f84e3264e143c31594b0860314bc01342ed92a2009c1768eb91d92016456380250d22353c04f8007004e076c0f18047008a3ad473a852f017a0b1445d883710764c94444923f09c614e429b94b085db009c2fe85f30bd617e407582ed060237a41218ac686031a44003802703c61c7c180852f26a202f40128047008a0b1473d866d28e90c063488059013e001c0ed81e5005a4ffc33588db11b24b249929327247e138c28b85390a6e4d44a588009269e352a176c007004e078c785852f158e557c05e8025008a3ba41628e7d27fe4bdc45d428d804a00b40158eb51cea14cc17a80be8487002495b42238a2e4c72028c69d11a900be36186a90e5a1c32003c027000e0144017822304863b041518e7484870aa414d8e82805f014401789511ade360c105829d1acd0146028822392a2082e022830080a300bc028808d8d4a19e402dc7350d790146a898e8f1cea0a246b74007804e0bb40038051051a023402d820b04461e3c757422385121e3c746420b9d3e0a24740405b811a016c378828d05d636f4004873708b6114495b9558811b1cdc33c93e080b750cc14680510cf20bb475489391e363d1c14982eb1dc254343c48f4280a31cdc33c9549005e01446af8d6b05da35fc39b86790be6114422b85f927c2168c1fd8d9307a2162c66494331b1633343798cba80a300bc028805b12b601246de405b85da1cdc33c81e70be617e40f293e1038213fca158009030654ac2cf405189fe00bc6ad82ed1afe1cdc2f585f90af635dc2b5802f1afe19e42f985f927c2364c35e94330d46362c6bd859f0b0e1ee46964007804e0bb4017805104461a0c6de82eb00920114a868025009a09841c2800700b6360c6bf879d1b1d016e02d808d1c0e36e47958eef035615ac33a93d7110e204ca908126811b0a5c6d38df91d563a5c9db81ab0ad6221c409812703da38fa02dcf13052e3a7a003c02704461a0c1758261070a0144a8682ed1b7a0134024857f001201141278343005e17cc2fc8a2f1b624f142d1805b0416001c6f08dc71bda376c04693b6841738ac71387931c6d001e00380e31b69001e003858b1e5e3bf4709866b27ae023696793f6800f076c0f181e5000e090c122899d12822584500847104161ebc16a4007811a384c0038dc2811b02343c98e06811b001c3c98db8800f014c04680071dde1e7477c405b8be617e42d180252a3e35fc6ad8d551abe35646c984bd27ee15ac082808d00b6162c40789f50fc5088e028802f0cb2088c6c1802f11a636c46ac48d3805e0bb46bf88d3278a1e4c6c948d38012234c6aa80e51ac5088e0178659044628dc00480711252038c4698db8946f00bc32c822303c628dc49480e31b720bbc29780bc945f079c2f985f903ca01d41f783e52806167c0c5422385da0a8c017865900a2088c5178009008e36940718a371b9d28be17682a3005e19640288223098a09240f381e9004601c449480e311a636924b7c79d1d15088e32c85f30bf2143403c86b128064f14a9a4051805e25bc111805116d9) (ReplayFast.packedGroup 6 0x204777927b0932379a93dcef319e63bbc854523f80760bda854c47d096d379e6388ee10696379a777c3651a87350c3e28d4691533bcc679847d11523a6e24b84b4915342a45bd88a91de633cc9518ccf17ca31c477080c90696103c74d48a9a152333c5f28ef319e60d7c2078eee903322a440c523384f20ce2918c06b287d42a677990a919e5480e03593c8a3a3103c8a350a9893611f425a50a5802602e283ec4a1251541ce05782f69e8f16c49474f439062032442b831486371bfc18d4f3d8f92351a79bc15107ad04fe30e813e9e5f18d498b4f2ba9de4b4c13d80750b490c6e066831a9e471f546384f1b9c0e2dea78bc315087e0f4a789c0cb0c6625ba785ca8b18e22dec6e48cce9dc33b846674f07a77a381a779c7c91de5177e6ee80cb10410f3693c80c9079a177c1094f03a77a110277ed3bd1bb93be608a813b03e607bc30680a3183d384e709928121053bce3ea8d469ddf31c45bd8ee101923a4a774c6e305f13b865f2826b18e13b7e2f285a09db7171c2bf4ed780ce01bc0e94ec9838e0872760c2bf08c1049e0b7812389ce1692001c1270006048a75ec5e50bea14d275cc24f07753ad61268e5e9d5f1ecc15e8460879b077c93c8855079a21b274bcb091d2e3482703c6351c0d22f66178db11611214e0b388bc9043208441847f58fea214a755cb291b622a7a754cbf11b622b22745ce8b17fd3a8e06e90849d3f124410943d9862a10fc1ec4e7981aa39e274dd0a529ca476a74bc0cd0692184c9384dcf819212446e74e93a10e53948a34e8f814636c48e88e8d90a22092745cdb115b53a2693f80911bed3a1e90187b524093a0e03a827e9d031d8c1dc4dd78c1e1b546eb4e7f81023eba73ec64b27c939ee22a844708b638c273cc0d3004539c6307861315d9397e1bd80229caf359c6734e53a62a1244a6a43cd862a0f3410649f580d627d2728c12d004539161ab8353171938de19c8e25067938ce15f8340825f49b409782029c634a6ca1e84609c5f0d341a98bf09c570114a3b4e2780e24f12712c0712791388e101926d00864c3270ecc4917760d2c8428bbb189232aca728e1b84d60d2c8a24e1984d6420a709d08121160a8c1458f691bc6420a705c37d08c1381e06482128f03193c32587809bb311f46ec4dfda10a37e66fc8c5b01962cd26fcc0c9019a2d926fbc21d24fe01bc06d4df3a4f612aa6f6c47d073652626f5c01b030d37a61ab834d1731379e7d291451bc701ac13d4de1812e0b0a6eec0cb0c66084a6edc4d70ba615fa6ecc2f9040b0e6c230413f827e081209ec61d0279375e05394ca9b5b1b546d64dd38faa32126e7c62f0425372606481510419371e24f84609b87351c3ea8cf49b730114a0c4d6788fe359a6dac1590c5e08426d8c61329f936b605382d890f321e4429470788fe49b2382c0a72a01144638287070cc50e462488510806b00d41c84da78d264e426d2c0572a61367601c946c8ddf002c377428380f20a0a6cbc059247d364e1199504953718bc54d4d8f88fe52926c5c46d28a5361e02b944a9b0700e4a354d7f806e51c20f0c10d2859041e0f0810696db11c45b6490188ea24026bdc039291935de03290729adf1a1ca864a41806e29026b5c4732999359e30e94489abf165c9804d5b85224e826aac0432731232e03188ca9aa3126c9ab4d4fa4661e1c3ca8793246121fe0f1887e843f079410f47fd88f60802133c68304cd0e961d287fc8d031a143404d4b809a517a696c04d2689333624d816a96db1844a854ac78c721744323413da4da080c048813c946f182c08d847503e528be233835309551106308844094031204a5f49f580ce0cea4d6cdb71b6a17fa4ced311042125be10983cf01fd258631781530421250628786090bc124e60b4849f07e124a619c833d0122522a480c61303e923562c3907c91a7187c1014441814a07d21a3c485068e0acc25584410a630f0c18a4267808a0bd4133452b8a5614c42ff48bb805a19ac34888bb01061fec3fc92c9264a50342d7953e91771a44016866b0b7a16dc9ed940c8e071afc38142838d624b5c31d828304390e462b6839102491ff608592d48d87015ca234681809650e22fec0390cee50322bbc069021206fc0c3456f8ade15dc1548297213d15de854828f214515be7b68f6f05223dda2b3cf6d050a3daa186d095213e0a247b741db83ce07a40ed43018d860bb63548708811b19fc9c9405d8ade09c2013c2ed0ace02341808d7f12a2001c013845b03c61144297805d066e0c346bd84c72aae13ac0128043008a35dc6ad8d67017a15ac162946a861b0c0418682ed08a20174a8385fd0ace254426e868103ce07a4a9b8022861b009c176845b08a2017419e872d011a0c044a8852f0ace35fc003820b09fe4fc46b38d77058a00e4a358569260e363a02ec5fd00ba4c0c02e82490bfa023418082ed1ab2159c6bf8d6f12a2001c6c185771b160c3438f868f0ffa35ec263955709d6010c6bb93ed1ab51ff60f381e909ba14ec4d680230d03011c286457780ba009c355954680bb17f4046830105da35642b38d7f1ade001c0138d6b061201742bb8d7b20e6210c4498901275a362c6c9872d281515de6b58d6f09d615dc6bb8d8b283e13cc6c145fd8bfa2542176c951004e0bb434043018ffa0c0205fc677017d1c3633b80390e19)))) (q (q (q (ReplayFast.packedGroup 6 0x1a1c1dc4245848a370c1228a310f860eea518c2451461267624980cd0dfe18c42878542881b0de46e343bb9e7a33ca169c62f0b622672122c24508fe4dac169840c85af18c494242d3848a11fc25a85310192091423f936b25aa506415983bb1b1e3a3c624844d092e0edc6e48e13049e20b4418882f08e6213442b886905ae0b4c7268e9b813e4b1216bc0a70daa0b5a624cc4914c13a3e1a48530921324243dd4d8f9b1e1134a734d5581022f921ddc24508fe4dac1dd840d9c5e2dea1ddd4190a62355412283bb08fe4dac74d80c905664b546e493db106220bc42b8869081a3344a168cbc9c9b2f142068cb69b93381c6e48cd0881b0544135840d1e2d355629888a927950eee45483bb08fe4dac52a83491aa938be3de8b7c879b032496a83cd27b6200c04080f69bfb4b545bd8d4717ca381c0648dfc9c272dec7858ee11e8537f604083769aab22a452a8c49951a28f415980c914fe1bfc72949d185663c1a45ec7bd1a1d1bf67548a8a877711fc09994e129ce11341da8687279d0dde1e780f686e30d0c25c4347807a0512122ce13068e22a41b88fcb048a38bc7918d47115230b415988bd10aa50b468f43718f5a09147918487115238bc23481dd068e0ddc05182b31b623a3c45e886d104a1f0c3da837110a2457c81989d105a6093c1dd8d55211e03346904377848a128c1bb424583ba22a41c286fd19e631246038475014636c46fe82451b851bf637e8e4c9d1b01bc0c04e4d8a6211dc0ee834711523a346168fcb151611c41a482b313a20dc445e937b185a0acc24584111c9a21b245ec471103e212c0f788bd05a5274623883b70772093c08a89d09d1b14c423b81dd068e1eb423a8e8d01460d241598db1103e209442882d3049e0edc1b88379285621b2746c8a927c9337e15982d293a33a340f748bd822a3ae237ec8a90dfa50e243ec49b29cd1bf623b853126d60d1c45492d5283211c41a482b310fa0dc41bc86fd056611c40ee87af10da1fac40f882d1b623c6a43ec0a308e222a41db83b9049e3a3477c46fd9a8e22f45be83cd103d14c69808c70868f14c41a386f995c21f245844377915250ea1a3c531115250eca1e8cdf1b86028c23881dd070a09146d883198f9233ca122c4930f5e0acc1a4881f104a2024413885510da201c428887d06320c5412280f705b20b4c37e86f900ae0a24339802b04aa20dc387827306ee0d1c4e887e499bf14c4a1e80cd19be34843e18d1ea87b3c8c624543b980e30b43e18c2ea87333cc6038db1103e21546e18c0718920d241598cdf285b124c06694f6a723126c93f537b86f2333a783c4731ad64dec6d64eab9d5202049c84ea98f7a2a32298ce8b0a613a4e356877c9d17126ca6e453188ee12d424b85311c272c1c6fcc7bd161114c67548e1325aa5064051847103ba22a474582b306923aac783826b1bf203dc7498081147a2a343d785309d5311dc4548ea9096950ae245849319a10f3693c83cd1c0e3342a0fc7770aa216bc0ac85928a6314c47034e8d9d1a0b4a298c82d10621fac42b8530a83322a4a05cc2d27cb1ef46174ea9892e3aa247fc82911fd384e23b936b1c254bae97583f49e0f4b545f28b8d15662f9c58f8f071b614b56248849316f9384e23b8e9b1c253f2e61680a3160d3bf658480a3185d3bbe7e58fb705423f42709c0dd1c2622a46fc93e51d163bf413d94ef210e4b547774efda00a420c135940a9c2711dc9b58e1329b93aa66388c41166a3aa462d848d1df93aae40192791d563c6c6a34eab900a202440192791d56381c45e53e5988231cc24794189c2722a49f28477089a120c24b83b5026e4dcc6fc94191d164f6c1358e12a83331c46398b351d524ef4a8d53e591521a1c1d98263001a002401f93e529b9505e2fb85e90af5502e5c680a315653a2e6678e8b19a22d1c40f849324f2381a9f8c82501464fb6159885105a54f9624b849b03b207442e6818aa7b74e445f253c5a78a4f2e1a4834b17194f165cc835117e14eb606680fca4a349bc08051dfa4a206f2852c60d27593f66478803b214938766248dfd1c393f267e491af23be3f627e4cfc9052e0a8c8cb53ad823607ca9d2c28b228d37a66f48bbb069631227e4cfb905163f22979c11b29f541ce23e825920e548fe23e8259247d1c2e355870aa51f113425a50a98d424a3c3be4cf5814a07c2454cef3215222a424c8cf4a4f711d42204e1ba4f620ba6fec0cd19bd22a67798cf5215222a424b849b25e612b49c893010696386ca728dfc9c3722a497990a9092e4e4425693a11c364c029d0c7bd19a14bce25c92f3115138660648e18a7331de40aa8f9e933b15444ce53938ee6331a9c8c7bd17cd49ee40d81baa15342a493d48ff91fe1eda980c7bd18e542a698090a88a6714cc17b538d843a01bc93f5351811223c401e81fca68f124c18d5345a64235d41538d84a64335c475982ab1d854c7e3b183b6a62301a40c0530784d6103c8ed530191524bcc97bc7bd1b854bce1b28d44903b201c40e52eb8d5e01c413f52d587964242969c06726c54b3e9c3946ea583240493780f6a53b4a7414f829322654a767d182871f414a3e32786bc86f70dec2305283911a086218dc6ff0c620c6c94187baa4f73bcc67ac8a90f7a33d2777c07100ea41da6f3c069030d22a67798cf3115210b42138a8b17ca) (ReplayFast.packedGroup 6 0x19ec33e83b6aa73181c301860115d12b663ba8ad89c1705147055485a90a3f3c1428fbea90b0a6c147919c952f029454b52f78ca6197c37651eb8d0652128dec6050c0e180c578519fa5ee44da0a0c13b02820222070c00b01c10ef601e83bca33303ac0738f52950716fc5414fe5905608427ddc0a701462a72541c5b30b722a0a102c3a70409290e521840b14893bbe7f291991f760a2c1518eeea3333f9415582951ddd3eee7dd829723313f968cf8fe5050e0a7c7774fe5a3d60a247f2519fa37a467c1498fc09fdf3fbca9c828b05463f3aa9ccfbf052e46727f7d1c91fde0a248f95537850e44d2a99d5332a6d397e23f81e32536397c2305537aa6e0d2c1a48b86aa6f2fbc1a88b94aa6b195c3258762a63f091c12686610ca64c7a826d04d05a246b2a4bc48b292d3a0630286030c0234121ddc3bb1d0154ce1a9834d06ae2e126f5c0131bd523ee36a847311f554c600a800902950856317815904291c1e0a9870712c154ae1b994e2aa0b08b459f54b1a70247e40fe43db88c20f6c19b533b8d864ceca12549b8d0e1d929b8d371293632729b8c75b2a090a36016828c9073020c41c82528c3b1874101536fa6e21e9c9b7401fa962007c331552980de060aa8cd5191d19549e057813103f953561f694d489a70dcc26943cd80ce0f3406c5525a0523e940719084aa4300ec9a948a9801622a2a8fc00b00120362a8ec265002a193c1c1551b807e0222a8cc01b002a035a00fc019003e035aa8bd331070554568d687a3235d5356086874b8e960e0a9ddc48d27754d7631880cd29a937e624787791bf24d74a4b531988da183498c4a9f83ba077c54f5513aa2608d41168a9eaa272b841128b4eaa232cd41128ac8946304cca7094e7089a28c2a23c151288d543605a8c8aaa1702949288440aa0f03244b74e078926381a976d2ed291d3c5e8fc8f16aa0b1d6464a54eba9d612d2995c7a324250c1618283d29e6f1ab49954f2f9e6e3cbaa7bd4e310593cde41788690eea3cdaa77c48d092a3342a71c2b308d61faaa6ec47b147d3cde1b984031e6d535637f948ea99b11bc3db4f039e063772709c01d002e384aa5fc71d22b152ee34186e4a963007400b80d691cb006c00a80da908b211447243d788060f5aa52c64d0ec9526e3af8d2e8e8f1d1c3b252bba576362aa4cc74d0aba0e0a946d499251a3212a4cc417080a32aaa46c37307294d7e2478df90ef205549af548b8ad63672a3ac16b0efd4e4e3ba939291ff1d6c47f54738036003405c5471803602e26fcc62d1bf151be37a94da872f04841cb546d828e046c86d546b8936351623c84b69a8735146a15463a9c6203254dc0cb1535517e30894caa8a71f2464f544b8eaa1d7432446a38d46198a1fac44507e94a362058c7ca4d3010c9469268a8931bc4365873ca88f1234432927907a6083413480c3066d4e963a593a4a673010c99c53dd80864dca08fc16927b9045e08b811f0fd951163de8c9ea5d7202c0b492eb127150663419418a87f0ae494c943d85f250ee02294398cfa0992a0cc03f04c9502e33d86bd0cae1d929f2c6a51c494f6e236860d024207ca9e7c03d028536d62468db4a797192c3b253c5821a0e0a026c04d28c54eee0ac862f07ae52ec10853a5801a0e0a9d0c363269123f633d8764872f4aec1cb482791fa209c6c54901801a005404448ff8c2611d447f8900a6f70bf417c9333808a51ea980c4f50b414bde9d29166a5ab011402183b4a5834a149c98cd0a50b1dd43bb8d3aa507062c0e95059a0ae1e8c82c4fcb801205121c6c33d071a0ce27a1c013001202ea791d54906710c6624a951a848b3c8c6a18f23048a351c18c8f239a8a091497b4f1b88ee533a785c4a11e153c5e30d85350bea1602785d35101aa01a410c4efd9c1600fc1da4ef988ee3bce21384b4848b11dca6782449d731264a734e979b221ed46c44c079d2e301a755c33906760afc93e4ea989ae4b6274bc35117753a3e125824906713946a5d83d29c270364a834e0b876a0eec1314dfd8d061b9a6fcc7790f75371e3d993ba9b8705e40b980229b1f0c6c03a83369aab12346ee4d318f62382a18dc33d066e1aac9e44245848a0c6c2138a76917b3eb47d1828b1f4122a600480da879b002c044431b863611dc53b431b94ee0c6c4548245278a10b41e6849b281634c42f1938d24fe030c6aa80a71b1e187c45e8d0c9aab09ec6aa8f53204e4d4477092c11bf134c61018d311b1f363c7e54d319aaa3d4c6f19283204e51740348ee1001a00f402081872032540c3de8d30879b091421688a9278a0f34a058531014e0acca158e13117a4b146c7c7bd1df90c6e04f8dfd063629dc2f1849b1d110c6e53b809f1bfa126c6c786fd1ca20c6c6b38e890c761dfc2eb8dc30b7a46143c29186863722a4a058531278a371ca158e8f1a8e3b8468f877506353a3e3de8e969ca3027c6fe82451152126c25b83af24da39426aac6fd1d563552728c3691c3b151c05e4dfd879a22a477983671c390f364548245278a10b4298940b0dfa0acc6fe8473079a38ba694c5bd1a5139363a887e49a632c24546811b1a6137263a292b10ec5371e9d08cce9b8734bc3de8d309b1f09142168a779de629da624c77726651c1e417881b03711bbe6b3847f03c6187ca26887f0dde39443834a3187764f3c1da43bb876a)) (q (ReplayFast.packedGroup 6 0x26be34393e6894f3b0c76e844b08a612cc25387718ee22f024c1c50712f525ce2a58be68ee32eec3e08bbe8e171ecc193870a8dcb3624ac58d708d331dc4372869891970124a4a477189961344a4d95c88dcb526c3b795868d33132c268c78d2b81132e2828e970cfa17a42fb877109964f9c2bc898309a23bb478f86991c0a4e5c3c58ed88d331a6402c85711482220499288cb09c638a44b9877317b5134626587891d2e132c282876f0cfa4f9c3cb93cd111e4b2477d8ee509a24e5c2b58e1089a300b49a184d12b9e145c37249839d7e1e247664973851e0a9475093b31db1132e3b885051d2e19f426e85e90bee091c9f38579135e25cc2658ed10142082c0788dc489971ecc22e87b10be2114c2fb86a10efa1dec95686630d7a132c39a872f07d23c6479c8339130526be26e87b10be217dc75b8eff0d424ab44d78e9892e71b2c28285f70bd219f49f385790ee23a5c26e87b308ba1ec422585f108a6091c4fe86a10efa1dec95686630d7a132c39783e9067212cc4b989831d5a3b344d7c28f271d25ce75f8ea1051e25ca4c1c56913f6260c4d787a106963a1a4fec5050cfa4f9c790879b1e991dc62828e970cfa12fc2f485f72b161cec99486bd2a921a34350950327ce15e4ae786bf2b9a27f43b88eff1e9a3c847588569276e09046998e4d110127f6338866f1df51dc635f85f109ba17dc350859f0d1a1dc43c28f1e8ee312fc2c393cd1a7e27f44498771116d573e79c8f190f120282ae6c5050cfa3a5cac5873b26521af435087192a051a6e149869aa7cf1ec47a093e6aa073bdc78e8f351e9200b433893cd111e4b242d38d7f1c1f3d147a08e0e9c1b38347a08f38935b14844d654179dfe02842908dc49d2f142474b87350a0a19f435e8d810d421e3c6ca4e978a12362433e8e97282e364435e85050d4236043c48d94a82f19f43d88f410a0a4f9ea0b87629d2f35e4338867d0f6217a439d872f1ae2363446b8d5728763a5c6ca95cd1e824f9ca818762ab9b3644282879b1b013a5e6bc85e90bee1ee4ae69397075a16046ae8d911d2e15c469b55cd8f2235d2372c7b30e6a1b92ae5c5fb0bd2562c7158534ab931e4476e55c78f0a3cc2ae2c7950f0e3b4ca4d8efaab871e1c7a246a3848e19f435155c18f0a3cb2adfc7330e1156f60748e5cab7701540ce82f0ab731ecc38a87170e123b2aa92c0f51ca937f63d987b1098e549217ac7b31bfa1b9417a85171aae00cc98e55b78f661aac389833501d63792adac5972b671ec4ad8c6af0ef556bead78ea129363ab42ca87871d6116563d88594ab5f131c3d985fb08be17c42f482470f263ac479b86870f3a3ab2749c7b11d2556b63cc8d908b2b1ab42ca877aab573bec3ce8eecab5319ac9e155a78f3a3c02ad2cf0f0f0e3c42ad1c0f51cc9526e3d8949aab431ec43cc949b1d994ea63fc93252752238a863c06f218d567e3d88f110f0e3c3ca4dc3ad2935567604181af1cb94e3e3d8877b0efa16141e0938eab3736ec0778e5ca71f4e3c47146a38f661ec426386a2ab33145cacbc04505d24c32ac5c7392b15565608481c3030d564e3d985fb08be17c42f48eff1dd6131c79b55918d26015c46c88df0e1e4c941fc937509c60554178558f8a424c9aac5c7b32b1556363d982ecab170bac6fe55899e2a4b249db4c3f987e1dcc62255138b421dfa11ec23d2a25561e3d2878d1dcd56163d48f00ab07192c3bd44c58f661ec412384c50d12198a900c7b324023a54769869327fe4e7c771871505d9480626387b30bf61ec422f85f10bd2091c9008f370cc61aa4ac187951dfd560e9ff87951e91560679a93ff1de94806341868724021a4c3cf8eaca40348043cf8f38aaff1a443498e9caafb1ea43c98ee6aaf71e9476955798cd619a477d5577859a094a9dcc615277155d63cc9070a0770b3481d557388f607f2ab8c67d05d60982ab7c3ab27010176349805caadb22f41518297226555ae23c8365096d55a631c849b04394d0e0168671281920e6166829b10714cce1d69332a3db0f0438793749c570ba471551bf8b0a238e34e934291af148401988e311ad46e634a87e4a343066c7cb4feba26e451c1448fa684af00e412b4fe1a38246e42b491ba9a073f842b48fea9843308436a8d029fcf18dca504fc3a3423f0c7f382871fa546868df829f052646828dfd1bf051247b27e5c0151f95542623b83b709692e463688b9083e307c44528640a7734ee42bc46c5aa121b943d986c483e711b40f9556780e24c0aab2c25f04c2002432593c8823f10ac08f541f8c5e507a67ac61119e922ee02c88baaa5f00aca974215891a0852ab1c47b26d539c63028e70958f1854563555f8cf655226c9c46d1b2552ae22d80270d96112417e408f80ca023a18bc48b062d4f4e03793d29d1f00e4a5549299d1e24a2437c48f10dd163624a858ca55f12f4957555b891a125462255598c4e18a459255578c4e18a43118b78aaa701d485a4e9f81923a7aa92c6b10cc54666a9291991ed203c4802554f87de167a1dbc44d08860edaaa6c0a711f5552e00d800d0175551e1239546a6430a5c748497b92f64c829a4c47726914b5696a9372827f11fc09f53459f4a456414b9144881b0794206497ba68a0a941548edc92e725ec1a68972aa8f092c17c46ed8d061bb2aa2c6cb004d550e96683b6aa7b) (ReplayFast.packedGroup 6 0x88e01987170de2039c1a186b30d961174229822308be260435893eb00f20e340be92d688bf0d0c378845d08a60ce4a28435d9bfa37ea111c3430de21cf2073c0111dd6039c9ff88db2592088ca928d7c8447004477582230a0e3c041ae941b1e82380a1aecf011daa3bac1a1844b08a617a42fb8f0f0af239542588569094a2ee2111c0111dd617a42fb84bb1e1e29047018dc50a0e15e2073c011054e0a441548ed51d3a039c6be40338022088c7758f092b163aec1ae8f0508be35f401982a705223b5474e80e7a7fa12ecad24033841636cc019835d1e0a562c75d84cb1e1a117c6be8683007e0994225845327fe236c964931d01ce145c6ef84a700ce02242a58063085a12ca265c20b1b6600cc1ae8f052b163aec39684a70a2e4c7496488db01ce377c8e78e9d2afe0a44475445f841636ccac580f11d750d76ac58ebb041636cc28480f11af9088e35182231e4a082cac58dbb1d8603c413fc4f51b09088e26387b30f6217a42fb824704461aa433187090d061a1c3998ef51e7213c427a854b1e3215e42b4827f05eb2f645ed87c117a9088e111958b09e23c643ce89af1e71088e123822305ea37f434184f504fd0bd612e8e91052e13d4372425d85220aa427a8d6c8447117c12e835d1d8e0bd495c822286bb0d7479a820b23d636fc0788d8c86bb4ffc46d92c9044613c41ae42238fee165c012822288bf00441238ef50d065714ac9425d898e1ecc2fd845f0be217a4123825d05ea56049ff86831bfa3cdc9008f492936570a17acecb0d1e52ca12ec4c70f6617ec22f85f10bd2091c12e8ec70d063cdc3c68ed084bb236c964825d1e6a082c6df803309e23c74a0d85a71c1d097646d92c90cd6097427884f506ba1a0c25382f50a2e00b4993435d9e32506c3ce8e0c84bb131c3d985fb0f62117c2f885e9048e09743568f37298a1a1c79c879d09e23c6212ec71f11ba2174162845d08a6097419c84cb1d620c2c5cf8b9d0f860d7212ec4c708ba1ec422585f108a617dc12389810d624fac03c8dfd298a097496b82fd125213c40bb85a28997117422983390d46132c18587b9173d165e3d986ec8a6b1ed44fd44cb9d4a1e643d28ead29363a52253c7b329750efe3d987b10d76198c4c587bd13210e3e019958e82bb154445594fa80531e740ae4011899600442d584dd0052143213fcd8905523b1a014c0110b5626bc00885ab099617a42fb857900523bc4796827f0f423b7213fc5690cea16ac26e85f10bee37147048d7f110e204c13f85a11c5a16249fb875b1a5509fe01f945c805300442d585f70bd215e401f86912af200a477d827f280e38d4a2e802902ba004213fc88f259235fc7088dc502bb1ea477240298f3a004600887990051018e3e787708033236c46c88df25924c941fc88ae80231a642658f311e2a3bc401486fb0f62114c22c80110c961a0c3bd877d1e4a16142cb83c11c5a0fc46af80631dba00b40ce80191d86260c04187f9264a138c34a95b71e51006600c8f290e661c2a00ccedd033a00b40318675097e1a5435f84e3111e224444992c9077e50340ae80050ea622da008c69909963cc437d8edd1e2a3bc401487b30bf61ec42f4824700220124131838f0d5e56d4ad98663003238b4283827f1b0a067425389832b1636e499b83611e4a14d46dd8f290e3214844f244a78b9a244a1c7cedd1d4a357c032802d05264e3c3538f290fc637941c787f92b390e3e387932511924dd44718e2d078216140e190c680233b74778874f0f661ec422585e908b217dc12383b90b023824132838f0ae2004401f8ba50cc6361435782931d4900a637d8699099600a478a8edd1e5a3cc42538d531d4a0a4c6afc5071b09354e34387b11d2d129e01484cb0df63c5479686870f621d8c6a98f251de217ec2f484a71d8636e46dd85350a422f243de8bc6894f0d0c2534d53ab16260c253c5cf094d00a637d80290cd655ea014c6fb0d321eac74388db11b2237c964932507f227f40148ee51aa63bec7148e4d115f1a4401693c32b7654fc6cb93270aa218ac2878609115d00a637d8f411abe3b9c7698e010a0e35e402c80290352020a773cf410d0e1ec43b18563281a56a401b85071ab926b62fd85f10bd217dcac589ac9d0f27f434886fb1d0e357c35c8e218fa21f145f64d5f9e821a1c34886fb0d321ec47768ee71da637fc01b87630ac650344409325255a357cad98e210b0a018c27152ad9d2a0a5c2838d749ddb0aac14a8eed0a0e35b2776c6870f62141c6ca8e978ec61714ad94e878f4a3b92714c2ab1c991bee34c84cb1c52526c37d8f2d1e9a1a44abc8ea11d5a3a5c46c8e87271e1ae4353871d1e893a5e7508ead00ca1a44387932509c616143bf83c126ea3a1e14b8e4d8a0e364237dc69909961bec3cc8f308df738a4a4d84cb0f321bec7438e088df73bc433a8ea11d4a019434e8241097e17a42fb81150ae229042c088810e1e4c9474b88e326361a9c2c28f290efe0f0413a86ff0df6393469b4ea18f621abc1f3877c9d2f1ec43bd877d0b0a0f9c4718ea49d0f132c3d888cb075607348fc86650c961a0c218877b07ce161428387991de236147928ea5005a4e3c471828f111e3b0c96482e9264e14846dd4e298996526c78f87991e2938163cc8f1e9b8b00fc1d581c9177724040a449ad9e3236e44d649fd9e3e))) (q (q (ReplayFast.packedGroup 6 0x232c2be83eb0a0213fc29680631c0a000402e80290d12232c2f485f70afa140427f83eb0a5a1e8c031d59b1b0900a602e800109fe039c00084ff00ba00a402e806280531e7c0148f1e80c7018c79640e781ce1e6477240e79e5a3b74031c7a11e29017627e8000806716149e940118ff247b49d4400180220004019805d04fe3c1202ec6a30a1235f2019c001006600443d987b10bd217dc123805d1dd63c1425e86710cfa018c9cb949b1c0616047878a410ae2220407385350cc5039e346869f0d421a947868f111d3a1afc3a082410fc9018e0088ed50a0a3c0403186a10f2e3c42031c0111daa19f401987b30f62091c331806301ce3aec1df89870e361c2478640e78cfa004477595cb1b7225fc2908db280c719f400882a505263aec74e93d51b72377c0718db280bb0004351806301ce017476e82931d4a1a8c4c083252b7a379202ec6a30002526c02e40e780c600043518ef10066039ca4d8f2d02061654ae341039e5a3bc42f485f71e2a15e42b487b517b1039e01686710d463b740738ea500ae13c478a8da51e7e1fec79692c90d0e3d041c78d7f1b724072073c6a31dba091c4c08dfd064a1a1c6f28f2d00a63cfc2788f1480c71a8c00080631e523bc401680330ce2131c22e8453048e3b0c46b8dbb008a039c11189810d624fac03c8dfd067a24a496b83c10d0e4d3c081858502ee13c479682071c5a3c5402a815f27b24eda111cedd1d863ca475286970616205c27881b51e29039e00080e70d463b0c0318f291de2526c1118f2d1d4a015c9ca884109e25622073c6a31d8601f44bd828f04463a92031c0010d46131c3d987b1048e1aa4331868700bb13c4796879b1e29000601980110f66112c22986670002039c7758ef72b1a13d435483410e2a35e43898eb70a960c0c154806300ba12cc1118e9881cf000407386b3002209741ae8d7d1daa141cac2435d8f661ec412384c709ea363435483410cc61c244bd868709e2152c252425d8f66526c1ae84f51b1a1aa41a087091ae2088c2a5825d09e212966c885e90bee15e46c0856905e9117e5ec87c117b50d76a4d80111afa3c3c28395a681cf0044073835d29361e64787435d80221e9476a40e7800200cc33380e729360d747a2879d09e23c7202ec29700b90d763d986a90e261c241a083030e2a088c1ae82a926410d76ad7805d80ae0172073c4f10002039c1a08f1d0f523b8a1a0c7b30d5256fa073c4c700021ecc3d8824701ce1a34331868700523b643cf89fc81cf1acc03e897b0066199c07392c911b61ae439295b90d5a47fa073c6b300fa25ec01986670f66112c22980e70e4a1ae446f83f906823c7435487090a9612cc0314341805a4edca0d84cb1b4a0d74ad140e7898e1ecc3d882471d963afc35493b70cc61a1c76640018066199c35987170d1e0004073845f0682129475b8d711d6625ec01684a70d724b2446f83f909e23afc3ce941b1b4a0d7476644a580020d0422f80e70d1e00cc38b84a5094e4b243cc84f10066199c008824709960aac35c88d911be1c3c1fc84d11df61a1c6fe95930d363a62268c667005a0e3c98e84d11e3e1a1c4d644d1805a4c7428b82ab036a506c6d282f100a60d746e095971bdd0d7612386871e820d72265ced31db23b94a0d8f411bfd129e34787170cce091c46d86b91b4e0aac74a8dfd0d0e3b943ce84f11db112966ba87a909490d0622f80e700661c5c33384cb11b62364964870f2b42526c11183411af236441c78a411aae129c6ae4341a9364b2401986670682361c74c8ead071e29046d48dfb094f0ba4ab7434180661bc496483410d1e1afc33384d104820a5c02b82730782129a268ce991baa0e3c03993631b510d06333845d08a60c0c1a086c31d320e3c0168da92b324c72253d2c90066199c253949b1d263bfc7a684bd26861d4c46844cba93600cc25387991b223d346d38ea11d59129ea4d86b309a1117e07380330e2e199c0088eeb1d7635f422f84a72592236c6d38e9d1d42567a253c38f1b660ba499993811e1e0eac5208e0288bf00b434787170cce3b54155939f11b6237c96483f9071e4c746d985172b2e377c0298e55035e0bc2073c01109ea141c78080e70f523b52073c01109761e74787400181ce13d4073868f00661c5c3338247000235e415486b911b21c3c22f8e991bfa1a1c27895aa88bf0c2c36142238be217dc35893eb00f2500c1f392d709e2168a000c0e70066199c46b822308be355c9998d9100024b2446d93ff04ba1e1c7508d94800312942d387870002365444192c71ad912962788d8088bf199c46b83430d960aa49ff88db2592117c99980f51cca1e742788e5888bf117422582fd1ade37045208d9b075647e2111c0330cce235c07383430d6625ec9ff88db11b2237c964870f07f2117c1118d571b5e00b4add931d1b3e1294181830b130236a2252c0330d96091c3618da91bfa0fbc2788687282e36dc3c48dc088bf0d0c359897b27fe236c96480e70d1e00cc38b86f10bd217dc9a193af1aba3d0422f84f10af1117e1a186cb0e7a2f5a111c3430d6625ec9ff88db2592039c11184f11b02506c2b48d5d1e823642111d3ff11b2239c46d92c9097a039c34780330e2e1afc33380110f5600b498e85190a3a03ac111898d17d61c0c38087e512e60c0c18586250a7e154c4c08d4d0b1d) (ReplayFast.packedGroup 6 0x24e46cd80a3014e027c1248247094610a4215836f00221cec39c956d23120b4489d40118392073c2a38653001e1984123893b137a4ed4128876b13c2136c00891388947029c00780170112128c21a8497095e24740408d651ac64a6a48ec09f1b1a4b1448e44a38146027c21384a31b1224da49cc00f002e13ec49c89531b3612ac0448915010235946b18daf1332128c21a4daf892e266e257929a89570d0c214842b132a26642448465095621ec93c8ddd133524e6124800f002e093412385031fd624e40444503893e05f432d82490cc2093428181690ef60fea281c1e50492003c00b8247011224540408d65117a4a6c25794a689f70924125824707824c8c6d4806106960d646d789931342127c397833880c309248a28247226a0924991800f002e0a247d2945d0a16022427d850321f2455c0e4915522a601842c490d90cee4aba6d7c357069626644c984991c2536a61248247226e451c14291509b3f091c124929d1b3e091c124929d050e0a84284914a9b4f092412395372289367e89982950a1244ea6cdc249048e467c2848fea8947128c1ab8d9b0492003c00b824701123e9445e8fa106de1cdc3ea8faf05a2268a6c4c47f225e36241224d9b813e0924123807d01024a747f584291b1a245423f8203014e187c48e4d8d921a028c48a4d898fc21f4c4eb43d786e60f5a523c0a7014a2b0a3c5c78b245a1e2491c478b8f161e5c92c433d867a291c19b4d878026002405c485b82b210143bb848d10b536061bc94c69afb45b48b2879322cd35e625093568ddb1bb422043cb89420f2a6bac50f100e226c3f980f90a4a14fc03e84cd09ba1432669cd7519a516360ef858c9aeb1ef466a457388f61864897857324d935b693f938d0279357e04f80f88ae755a46a98d50843f18e410f43cb8c724d5c263821c85e71834090857285a7054c16942e585ca0bcc23043c787960f1c8f243c9a2360f248884d5d810e02140114d57851e4e526a9c0910086131a6a6c0f724de07d268ec22524f5323e31b941c991b18a47f2864098d71aac193838f04f9131e26390c881cf131c0734bfb898e3ad25fcc4c71cbd2f6e2638dc290a7131c42946ef898e1bba5eac4c71cf12f4e2638e309493131c73d413d898e04f2523c4c72a7528062638a00944b131ca624511898e14420bac4c702e9287e26392dc9433131c9a64a13898e4cf2331c4c70cc5008e2638022941b12fc8dc49fd8092519a476c8ed27ad27ee0008e3c93cb010c74749af8be217dc7499512935b1d9c860857a932326444d68bf50d9a2fe24d6c6d50d9e32324c8cc8f17f61b44650498d80020a741488e7293170a741428ea4930f253c4aa834512a51c96392867100720b34a87498380023a4473b82891ae126064c0898318d61bcc63749838dfe1bdc69f49819a3a316437a8d1883ef15642e18578815311d405481f692ff25fc87d8fa70322436a4bfd0d31f12063c7cb45ad8b5a25ec5ea85b517a525ee2dd85b117b916b65238a4b0b5a29220edc4c703b61942474c00d11d125ce9a289731f5a0a3c8a5497385520a447d149618b2245d2146c29f051924a61ac808101fd239e24b88e69227109c97c48f389320d7c9594313a29e464c18990908d13126cab544cb892e55aa263c689098e132a16dc2db0c81239e21392de91bb12544b043f5864a0fd246bd4eb097123460e781c50b490fd61fa9442915f11eca21459788ba165a455c44b096d217614d8285053a3f4241cd4051e8d20ae00082f6850311e414041f18b7607c240bc35104a240e23fbc66b00720a74a41459780020be2140c59705024a8a3f1c0cb291d084e41082128f9f0d7c2cb47b388f612c23d5d0a50236477a3c8c607046e49c23c3c82b0c81160630d8580837304640dc47538922541a3a0d2791d3d1cf600094648e6718343af92908ae74f6c45685728e3f0acc0688e52877311dc1dc470b86e610143bb93ba8e13103c13591f08e0746d48d1828f1f890ee61bc842707711c061bc84270df7125c1f846eda91e228440f4233a53a3faa0f8c233023607c2374c2370c811a262a586888dcb1abc81846bb8be6191a359c6b31ec603a480a46b381de03947bd458d8a1e1632357c6af01de03d482846af9fb603cc7b046a381ca03a47b0469f9ef203bc809469b86be4afa344c69b0d12286234dc7c50d12289234cc6370b3d1a3606690048d131f443de8a1e8ce700a487f4667853a0a148f943bf877e48222fdc6370b41169e24d93088b2f126499745958c72154e30c86468a6b19ccabb451d859a196228cc4a102d513462f1926c85970b2c83244cb941a1ef450944c78fa61f1c51244c58236437a253c0cb063112960f681a500050066335801887c319cc41c43bfa426164488c438f87c223ca1aec64b0caa1ba21a0c70f264a5084139427fa272455c14d8faa84bb11eca6742238c72191a081c10302be3eac075908882bf03d40768f748207429c7eb80e922ad039e23d813c80c721dca3a405d8ce20e3a014c02921fa162c8be40298b12161c8834011802243742b490e2802315b42b5917080030004014805d009a0eb47a084c50a0213fc27580110f4e0172008cdff1dba35d476a957d0d5e3a54a128297002101760148001009a01741d68ed9098a1e443d28f210d423c52014c05d00021a242f485f70052)) (q (ReplayFast.packedGroup 6 0x32430d8349069625b230dc775215d14ae0308499002e007424d80d71326269c24b84991352196c33082470efa1dd4295825112e114ae84e91b701da450a228c6ff01a2536a19cc629045e3a7a13ac74f00c2126424b849b090609d4251865125ee0ce451089c512ca27244da87af06e6077ca7188670f8e216c43d845113fd0ce63ad833888a3186c22984510ab207dc31b852a8ca3198424b865b0efa22ac45e89390d9e194249cc7c5144124763ad89569157152c43d87d30f8e2882328c0a10eb6271c3ba89b889b71ef450740bf8492091c05f8ec31cee0a2c74840bf8492091c4c6898b1d09018645586530cc202fc48e84b912be194423b847b12f21d940078247003a24e449d80610f6a136a4c4c5010a0e15fa4bec00f002e022226dc247138a251c08c823109b525e648e84b90ca211ec23b893b12be02fc3298661039e1d944bc84a30a0215fa4bcc6530cc21d940078247003a24e605b89388ca3092c126865108c1257e4af89a292eb08c4871495f8f7a269249dc00f004207240a1493992720b4416791b49273410c1669052923b02fc25b891d097124ae8228f59051240e248ec47b08ee247432982490cc2091c3b2870311ff23fc4c4491d923a24e413a87b5125627143af85d313ed24e63da89c5128e046448f491d801e008413a891d02860734495c249048e1ed44e289890f360944a4291ac923b092412387b5138a262412890e921ce0a3c7c244dba1b20b3486b44a389b61d6c251484585223f02381c703108a478c1448fde91ff1ef44c747f790ba3f22373d19d0522472219cc7bd138d02fe013929b08f611dc05f86e70492092c12387f706b20d441a589a113260ce439793228fef54b4495897511fe2622373c65f0ca61b9c8ad40bf804e4a6c23d800f003a02dc1248247017e247435790512362478428487f72429247632f86530dcd1fde145952c817f009c94d847708f62474007801d016e197c32980bf0dcf1b9c2a392f6817f03cc12482470d5e40fc8248285127624e42a685170a121404835905d0d2602fc1aa87f692770924079904904960ce4837830b136208dc49849398e5e41ac32986610eca55d248ec00f003a02dc32986610eca247449d893901e641c42a588bc9277197c32986e70a924bda49cc91d0ca619843b2800f003a02dc828921d117a09d405380a30a9224ea48ec6530cc21d94007801d016e197c38a86e7123a414490e8275014624cc49bc75b128d247632f86530e2a1b9c330876501e60d5413a90708ca3003c00b801d03c602dc32849198496093423c95472a8a118245ec9c30eb6285243dc9c10eb62822422c29b050a3f52351c1a51f0106260c481a7036206cc7c4418983123f8c0d28f8a831306240d190ec8d3f1a7c351819703464352351c69f1f16063c7cc469f834e06c40cd8f808cdf06bc0cb911c8a6711e4007824b048e00741b285332a8d140eab688bd22960a2489d44fb8d461a7a255c0cb01f9119e0408f8e8853443488591c2882718242c6438992be255406589aa86cf275c3e48a2084eb26543ad89a280c324643ad891e80230044124800f002e091c00e827512da0e241fe8061016e409481384fb0512140c7a9895309560222030c01104ea0e241fe896d001e092c00b801d0782119c4cc835700c2140c1b38953093a12ac48a8089010210d46b28bf8871325b4124800f048e00742b680b70712393c8cf8da90852529a1c4c00f003a02dc05d896d0492005c123929d0ed623c44cc944d0826265213ac0110496093433782751b4636844228979092e118423b8388908b19bc49b442983c610a213ac66f04ea003c00e80b712721dae24b94d08cdf09d40088249001e0934123801d06a215b405b80bb03c6187c3b5866f092e11ec9fc83f12536515c94e8e4e8ed7369c6d4466f801e007405d854706dd15b61248247204a409c143902a84eb0044124824704ea4094813856d05160a2481785091ea515b64c4856d084e25f22b6c01104ea0e264ba89890ca619843b2875b206509d6007801d016e119c49c800f003a02dc3b5847f03f2119c05d85170712194c00b8661048e0f041a8806106de21ec86b82751f4223c40e791390eca45046ed856d13ee1d6c4df4275848e092489987150ca6198403f829722761cdc3988765227a44fc8a0866f0f6a1a5c35f8275108a1b5a43dc00f003a02dc233876b08fe09444dd87d513891dae007801d016e119c05d861f03c6196c3298249002e19841268247078249b43b5835100c20d9c24e8bd31c7a39041448d65039223c23b5c93908cf078c3298249001e092c00b8661049a091c23343898022194c124800f0496005c330824d048e007418183490ed602dc0f1838908cf125c23d842b084e11840448e3d1c8235943b282891cca25d43ad89888713003c00e801106060d243b580b703c60acc1fe824b049a0f041b380611c863924723897908ce121c517887b24f221b41c48461093e263c703894e8713091c89a81f908fe43641c489748ed7368c6d090291b5e0d9a008c011123a029ca96876b08f624e24bec7d512f1257e06480cd12bd24e64bc8937931e1f0c4c4491d802225b2469cf9103423eaa3b5c09f2a5a234c4be44db938a1d7c4fb44a38eb226fa008cd9f002110a624b847b253500461e0893906a200440308da88023) (q (ReplayFast.packedGroup 6 0x18ac883824706da45cc25e8e671cd61544267860910ea1fc42c98d7f21ca041c02487e70116033c2639090851b00c48a7829306da45cc0168e671cd619dc14687fb0ff24b2497a870f264a35ec2fe865904aa18241c3838b09e645f46bb937511c64c6c15983c50aa218ac2878330820f155408389408627453c8c9831329590a36018914f06da45cc01681059b4a00d6282918680630db48b9832321ca14247da8031228610ec8b093d52122014c01a828d22d900d621d91610e7600c48a183a10a123ed419190e527660ec4282955f220e221c8c39195020a204c01a443b8062450c1d085091f6a0db48b9832321ca00dc14d84f322fa01641f0870d0142465439a955e806314247da8e690062458407880eb206a4244022807112f100c62848fb527aa00c21d0c5091f6a0c8c87281a9032245b49d9910686470e84352836d22e639a42848fb5005a1414279918722fa00a402c93b300ea3a0c8b6898b064606d48a18f3f010646543fd867b25ea10ec35e43a187424e5c8a180650762222c3f7843b0a0a557c8c3879b232910ee1b691730e761cd48b080a1053614721d8d3b3220e01541b691730cee00e421d83b101421cec8b0829b0a0a13cc2a593c307c2461c2d2897a87630db41d8917288770db48b9873507631414aaf9187276e46521d0d16d074245f427b87a7230d0e862848fb522da1a9426e83a12ace4c0c741827d2122441c21d819d0a0a075c2d28a5f1476034453e43a18a123ed402c916d06da45cc7348323074201c49ea91cf131645848c991430d2a138c078888f206a4b2497a89e487430ec484843239cd239b414f82a522864584024947728720c8c1d0928a876314247da805922da0db48b98505230e0ec426f888f112a4b243ff93b72a5e46547a09142876314ec8c9832701d645821d1c79d230d0db627e918709fe0d063d1918e8063424471580e3206900be7348da522da0db448c402b805e3ed401584f522f900be0178341231d00be1d191730cee015c015917d0d261c94018888301420c0c0179192874700ac275917c868300ac047c4f322f900c614286930d861c3c27c402b806200ac032c5091f6900ae0158031050a13fc8b9867700ca20dc440853504a635ec05082c50a2e0e8a032c69d00ca1c3c9ca827123260c0c028c72f01bd00c68c780311f6a03c40284031a31e19b4aa082851cce39ac0478815106e20ec38793251112356c98d88e30a0218ac8b980310bfa147c28d948f0aa2163a047d18f00a340d4336869d00ca0a147338e6b07623ed401584f90e1e014436190910606024406d806f220e0d04047808289f300ac336883711b2094c1aa86b8876319b434e828529121c3ca408d5b21210e8e39a86ea800b26e48728005232a35bc93583b1074645b477e812585563ed2002c0370d1e19ac25e87590ea21e743ad879f116e461c8b68241000a453c0929403220e064427c8fb493733d048fc919507561e7c8b649b5a2da141c3d4918693671e8c8c349ab8c1e143c2f049a186c24a624ccc42b0efd13b601684ec932f00340048186932b26545e087d517d926563de87c9177d26360fc926885cb000417240a98c2202a24c5c00113f91cce0908732930f079483e43918c520e424bcc00128cd25c602b8d5692db00f4a2b495f8b86323a489c497122507de30a81f684af19dc12b494f8cf64d9a22ec44f08b9165e22585969277000473b408f850a023a1edc49d07b50f6624583d890df18b44374939891a3cba49ac4111891246e2398dac923300046f642d789260b5a1c8c22f07212456000949e840b0004102445d88ba2922488c6050f8e2fb2295c3490a5522f645e8a150f7a286a45ec7d1127122ae4da89b30f7e26da43dc9190041216e052852a8ed30d2406687908d7724d405189968ca311b4220461b895a421a295c339019220821e8c1c5039e168a05fc479049223cc1af84992a8e2464a1980be81af10b406b43c98bd61aea1e3c55105e5093631c821c81af093412380d684eb1f243ea8a2081af0ed409d931e80c3028c0f7402184ea035c0308499092e126c32d8017004219843be83c9134a25a44db8349078e530c0c043c784920f1c216898f0a56248a1e4c66100c2125c32d877d04ea035c24c849b0906092400b8021097210b40c083c9130e18d41e8897112221dd40a8911306120c2c93b43d18492091c3ba83d1122e0544887828522250f46124834504d624540a8911287930f243ba83d08a5709ac0a8911087a309248f2911b04d625540a889168793253c488877502a2446a1e3c52b078e0f2488a43c787a20f1c8ed452ba40e0f1c88d427580c2125c4e587bd1391035e0308499092e194c330824704ea1d9406b8997137226a44bb834504a246d206bc0610932035c4e3861b1349035e3de80610932125c24d80d712a6255c4ac89550a56253a06bc0610932125c06b89c7134a272c30dc9b7131e14ae1248247068a09ac128919681af018424c89b50a5600840308497002e126c0c08499003a035c241865b0cc21df430d899712360d2406482292109186e12480c90c360d244ca891504523cba30dd09f215e0f4483c452b8a56018424c8017003a126c06b8275092e194c330861b132e0d240649085215a08943b487fd1269186e3308061092e196c3be852b0932005c00e849b01ae) (ReplayFast.packedGroup 6 0x648b087150e3a00d48c988370e1e00bc06f40538006463c018917d0d220db401591731f6a00b400287fb07f24b2497a88df263a015c9cf403189e200c2019c6911b2d006600c914f000a00ac7da836d22e600b401980eb212201c4001918f11b64b2498e851725ea09247348e6d00a6017428e9035228602449a7804501b612845ea935301760cbc2408461021a042c268821c80a700648a7802b1f6a0db48b9802d006603ac84880710006463c46d92c9263a56a446c9325049219ac7338e6b0142014c39691930d1e01548be84f1230e35fc87280f1206a4d3c6a9828280a7028400c914f00563ed41b69173005a00cc075909100e2000c8c788db25924c7428b95a911b24c94124866b1cce39ac02991930d1e01548be84f1230e35fc87280f10a9a40d4048934f00860f2c06d40558c12365ca9f85390a6e154407894a280a71aac19a93c08067000c8c787290066461c0028003231e0db48b9866b0d721a44278917c80670014001918f06da45cc9ff91930032453c0158fb5006602843d4916d00be014c02a9091220e0f9441e405f8006463c3ce91950f5245b40158fb5000a0db48b98f3b21ca017c8a186871195017e01682cd07c216f46ce403380060db401585ab0a1a1cb418040198006463c00c917d09e226ca00cc02b1f6a000c8c7869306da45cc0028e671cd6137445d850d00be2364ac880190e1e4c94883916d1ab654fc0e380332121017e001918f000a1a4c1b688eb22e500c68c380030681001600280a1006200ac7da40318062453c001918f1cd239b415482ab054645848b6805f228500ae001802b231d00c6001918f052e0a2c1488fb5228637d48b040058006463c002916105520a741538fb5228645b425d91950006463c28383a2800b000c8c78005229e0a5c01840058006463c0029143054600c67da802b8a0e26ca002c06506da45cc001918f0cd639a4015933723261c5c35f8915008a40d402e8521110222144438889264a238440986db0dae0b14002803122f90196001918f22da26d4092402b8006463c1b691731cd239b4009800900e201ac03c90911f6a45f4155916d293a019417482dd206a31ac015805c80cb527412f82630736192c326831d04fa0b0c1c7405f8d060bac6de8261001600241d3839b282a0c7432a82c3071e09ea02bc517006b000c8c787990e521c8c38e919522c202848c9867f278e000c8c7836d22e60b14175914305461962018ce6900be4244192807125d22452017c003231e0c0c19386c3229d000e001806480574e8c8c940038062453c1b69173006a000c01590e5005e450c33e8057051e50bc8b0405786da45cc018914f006a00ac872800300ae23b43388104805f015c33b828911d900ae0018035011645b4018914f272e450c01591610e62023c0178105a8660282047c67b285d00be015916105120db48b986770b56015c0168e691cda46542b493b709da360c440888b031a067c16282d10e1e1fbc883903504aa04240218385028605241b481f903f60c0c19583210af209bc230855b07823ff2001c035011645b4018914f00ae0db48b9808f014219c40829161000600bc9cb86530cf6450c8ca82890ad24edc2768d831102067c168870f220e40d46a98312820b00d4045916d0062453c02b836d22e60a3c01588ed22864e5c872402fa326023c05086bf06da45cc3388031229e1a5c01a808b22da015c0168241097a399c7358003272e450c144802f232a15a49db84ed1b062204445819f0e1e1f943f7827104e61d0c12a831129c6033e43383d6805f022c8b68003005e195c39d86bc805f0ebc47e4003811645b48c9808f01421afc1b691730ce200c48a78697006a015c12084bd21ca23b49eb82891102450c3f2873f000646541d688fc800700c48a7803506da45cc04780a10ce243949eb8881264a015c4768289228638ac81a888b0ffe13cc8be931b0a42221c409888511c2464c35f8697097a09043f2856b0b561d3c2bf800323ae0b1436e86db0eae1bcc64c40039c5640d4018914f06da45cc016803503561cec07190910ad6022c8b68385005e000a047c0350b56022c8b68031229e0db48b9808f05120a3c8a19161272e082c39b957105d6439481a8385075a15ac0d591950afe290444388130007000c0518a53085a0dba047d193006a022c8b68031229e015c1b69173011e450c9cb90e511da502433a87f9232a1c3c1d689712ae24582047c031229e464c34b8035011645b402b836d22e600b47348e6d005619dc8b088ed0e6e4394067903501c6424427986c722fa08fc88381c1020a0b141298837264a023a082c06f06d20dbc1818329095e09c4230884303c2224c8df40cf8e6e0bbc02194a70a5e0da498684991c6602ea045c031229e015c1b69173005a399c7358293051a450c045884110864b241fc88931b4a020c8c3818d035206748729107021213dc277917d232a238c98d86750c564c9c9e1850f0c12159441c408b8062453c1b69173005a022c067888a811f00cc471408b811e00c48a7836d22e600b40458895019f1ffc082408b8062453c1499375078635dc18188c9051a450c471931b011602849df919312e21bfc37b91610e6e2faa045c62b00ae0db48b9802d0482399c735867126864c9c2a886090a1e022c43a87fb0fe236942c9408b8a1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c10e4323894202fc10c42ef86460bbc50882ef0f7a282a0bac47b093605d2193c1250aed0c8e3e38322802f126c00b93f886470bbc51187d314210c8624b8ef8863b125c77943158c2e088a018c6370061071e2408515015649b405781c686271dfc00142ef8a960bbc1898a1c85df1f7c17742f38ebe0bca189c7c905dd0c0645690a485df0bbc2a2854b06010c462e78646860312f425f84c1060227644ee89cd139e0c4c4ea4301898612fc2608311060225744f389e913c605743d686310de624f429e81dd0c26163a180c4bd097e130418a8d510602030c30880a50a4a225c44f88a1105214fc3158631140a288c666927b0462249218ac4bd097e13044b3896312d60c4e30786cd0de618c4291936d0a790c060ae8301129a1bcc4a24311864227c2180c4bd097e13040ae8d5112922514061860f0d9a15049b6852285df0bbc2a2854b06220c4c18a87c306010c563df89e286270c444f48a1d0fb20c02177c2ef097e13044f88633019614fc453883506250bbe11482ef062a15142a5831d0c660c863e889ec863b0c044f187bf13d10c063d681df097a130c260860f10e2225c29185250d9a027c4ea919106010c5617787ad03be130c24485450a961f644f689e30c6626ac11688351bb90bbe49089f114460bbc2a2854b13ce285c3088609129227e43fe87cd13b10bbe3d7863303be130c25f84c110e61fcc17743138632288a188c6330c6a27ca180c3010c26183c49e43018f5a077c26184c10bc221cc41487f30602277c68e893e860312fc26082ef819614fa175c081083206f2166c47726810a9e15380cd01922d9a153cc5d01962cda146ca770fc229dc3e987c719f50a0e33386e6820302040dd881d020109d615c844506fe0be44d08045003d09ce245826b06960c52138c40b08221014534426f8c72049410e426385660d244ce425586920acc6eb88791235094e7ff923d052647ea125c24b1fc60a248dd424b850e0a4c7df4249803e050c0a480ab0c39091e2408202847f113494f41fba2f2161c8c1400f801e354a0fcc00f1ab9071e00783ca82eb003c6b6415d801e15ca09ec00f098d039e00780e6824b003c5ed4107801e214a06bc00f0ddd02fe0078bd4811f003c09e405f801e289202dc00f0a21014e00781748067003c50f4023801e2802010c00f0cc5007e0078022803b0d3411a8a2a802f178c10e40118dfe1c7a007c8ff0022194c1248661048e0074029802100be11e4aa3800f002e12e4a09842d00b600cc3b2808f0e06128c3fe8532802f003c0088053004211e447f865f0cb6194c12480170cc2091c05f80d729ba4d4400f8389020b159c147829b2125035e0088053004223fc00780bf0a66016e47f834b1155003e008805309720044029802108f223fcaa3805f0cb6194c1248247003a003c019808f00b63f22047c1c927f614bcaa8400f802223fc124800f002e091c04780891f91023e32d86530d7a0044029802108f223fcaa3865f0cb6194c1248661048e1cac479897d130621ec24d801f07120c32019c03314421f1c504408b8eee000a02fc0110496091c9f4802080bb0cfc02e91f505123fe202ec2a305163f4a02bc251073101262de90f2806b02047b640338fa6136a008c8bd00a60d941b1865f0cb6194c124800f0cc2007402b801f11fe01240088033016e017401a86bb1c32558201acda1006a12b42b6405d802209244a98955124e01744ac4033917a014c02480570cc2194c32f83630cb6007c47f847b071209241239083210200cc143861a8093014c024847b117a015c33086530cbe0d8c32d801f11fe0d94123805f136e26944b4822f0452032450789230c3253e487b9491138e1df44e58a0304a21ddc84e4049917a014c02b86610ca623fc1b2800f048e007405b808b12ca254c49382310146243c0248957123a09443b2904280930124029408b917a014c1b1805701161984329865f0cb6007c47f836504520894064890d125e01243298661048e24cc12889370eca426a045c931044a255202fc8bd00a6015c33086530cbe0d8c32d801f11fe0d94123847b00be264c4aa822f045226c448b94f921ee0e244d3877d135209443ba909c80bf014c23d87af117a015c47f836506861ef44d189650566077c11782291412247ca7c90f713de27144e486ff08d60c5a02bc8bd00a60d9432d866100ae004402f898f12ee1df4032c7750005017e45e805306ca015c008849b03ca0d8c124800f003a017c05b80350d7655841358e41253612bc8e8405f89360794124800f08f6558c94d85f113f6390410e828928ba359202ec0a304d6409a02bc053117a0d941b1849b03ca197c32d800f002e091c00e80db1bee1c4c9ab85f1253611dc23d80b700ae26c44c2899f13d6283c4e089430dfe0944051904080af08dc4a387c11295014e029836680ab1dcc001405384ea1ef44ed404988ee035a01acda3133615b2019cdcb1b9a4a6a018c5590b86168a015cd4b009215fa00cd3eb2a9d001612c8bfa80070db48b980050006463c018917d0d2200ac96488db273e00642a2802f8e2a1f746a1402b8006463c0158fb506da45ccad4802d263a182428b803122fa0164002805301061a443358e671cd6006435c88d9264a00cca9f850f0aa218ac43a87f129921e640c8815c803300ac7da8003231e) (ReplayFast.packedGroup 6 0xce4064882d106222643f985230f822f1c1988bce8a472f445e4850f291e512429146c3964a1f0459146ab8c0a180c53c46679d021aaa2ddc5bb0c7e199c1bf80cd16c11aae22f85bb0d561aee5cf87c117391aaeaac86411186228434b8b1b16324d74592469d8192033451c46978c521e1c19c469394ca1f04531468f94a21f0452746839f9221744228fb68cdb3d7c1488f568ccf31943e08c668cc7092c7e743e1893211e498987cf07c24aac9548dc714250f8624c82b906364c4c00a83e08cc30d2c7e4465f85fa1a0c17b45f78bee5264230465b8196318232cc2bb048d194e237846d15c9193647c94cc83e318940f8464986b60d341ab8b9a8c4f1f1c69b461d808a4d4a30dd08901c640b22dcc0c90196315a138c2710b7117f662f80cb1671178620b8a668b7329ac20e8c7a8b274de464387591905163e2088baa8af30e0c32b93c88aef1794a3c4573809a51ec2bc456d815605960b78164897f02ac25f45678b7216fc542456585720d8417b4555889e4e3450c41278b9a049a2a0c40f292d05960b2801e8a6714cc11785398f8e1f4c5c145338a2a126c666823b2ad614cc54887d7152514ce3e087cb151d091e055809d0bce091a28dc073003d145631e828c87170d2c1c545118cba19543bd44f7802a00240a444ef807a2eea276ca831a522a1a26fd0bf01d23fca269c0e91fb913060658633094e1bcc97644bf815e007a16cc0a70da20b621e5c749021e1582031c063079613dc25f83cb00c6130424c956b09be34f2260c51118d912fe1e584ec887733c43ba8ca887c34aac1c143c59a7e1dd466443c3984a0d445ee43b18a6630aa1ccc39917160d545ef439986b20d446134065975a1dd45f140638732018c21d8c2907860f841e284c116ee0ec45818225097e31b41b184b90856019225fc225097e35021d8cb7703be53e412e847b193631b46a090f71a360ec423582b309221ebc66586ff09a513061e183e1078a0e64031843b1852057424d956910ee15245638b0329ce332c05e85151a56326c090931906e6207c2608c6d06c612e40e0901a898311c40ee82b3091621b43d78d40897f004468d443b80c60e641e284791a820f841b294130d1243dc6368b7719961dfc064877501ba42ba1f0c06309dd0f1603184ec83eb11b40fa43c380c60e9e1c38d38871708bc42d406387160e9c1f081eb0876126403183c306c655ac2a480bd0a2a0f1411290288947361c9a7406387160f0c2a480628447088c76484b888770e2c260843a89130894001443b87c20e9c1e18063078a089421d8365097e1224251443b8786018c1f083c5087603241128ea280c70e2c1d383e103d60e6424d88770d122b1ca7380bd0a2a14e43b390530e7241c403184bf20ea1b5428d43e187c20e9c2a0825d078515061c583a70a8215941f083990ffa53e429c876701ba0ec42a485548acb05742a48b010f8a2c122a0c38b074e15041f0838b07320e9c3fe94f908f614e43b383c308760f1487b80c90efe037486790ad0a360d944e884be8aab037c4c090ca8a8305741f043a78faa0e9a29fc4431d1114f682980ef1fbd14ee09c81d48a731d6c3ac8c928a6f1204a934535815a4b121c5c7d3071514ce3ba8bfc8a5f2b6458243b187622ccc0668b628a433a7c28fd3bd11990b9e16e82e708c114766378775187d0db61b68b788a37342c3ba8cb48a2f178c71145158a2a029c0528aba8a2b304c0518aea89f304c4057957289bf0d645f043998732137c1e5854909df34f43e28d4089bf0f2c26f84ed99de1f246a044df87963424544839909f22ddc2768b031a82029426f8d1b019613bc18c451186962f82276c39907962a2426f84ed068611ec25b849700c913e61cc83cb1512137c2768343093612dc23c84f798520d445f044ed879634242768b7709ee31b46a084f91606029468d80cb075913e61e58d0915120e648c8825d28263d0c69e88f118521bac3688e7f17c113de6a08e0710621fcc9ae8d1a89db0f2c684839902ba2c0c30880a51aa2030c5448d4109da30a42388d4d09df02045f044ed89360f2cab587c51a7901960328d4089bf08c41148b0302ba2dda205c0cb081610dc2ef44db8f624bea0e3c619038d133e47084ce85df0bbca25411785de045a268c2ef0fd9133e17788b4898f0bbc32444c38eea32ea137c48104dd13062a483c2897f1ef461544bd86c61b2c013867908f24a8c15c931311e61b7c3528e2500421ec41c744a38f7a342a244d27b104a21441eb843b8f7a31ba205c6330dd90f863de8b0487af0d24159891a87970e642a583c2878b1ef45bc43c38fa21ef469f43c189fe15e21d8c0c90196316218cc319075f0f3c07c43ad90420c621d3c7bd19e10e8e3098d8a827f027c09f43a1998e1dfc942800287371d9c8c2408f81aa023a032c06519950e661c48d3b0f7a34e21c5c7bd1a750e263e983878f8e35021bfc0c9092202041a5896e86db1dd45a24367a9ca09ec03a93ee8683239caa98912867f12846bc821d02c202fa137c619225e49b4021849f04de02449ab433580be09d2182c82d105e1fac434830481a318cc37b80d125da4c52198c6270a1e4c5406886ff28c10cae266857e8057097c935802a80cb1dfc03243298232107494940b1893618ec19485a680a718ec0298220815b02b4058801e8653)) (q (ReplayFast.packedGroup 6 0x171ca0e42f38aa216bc17946fd8f0e1bf23e7c6370b92154a3c3c54b080d180e37994da880f180c2038a908bc328a41128a34880f1ef454743ff8bc2101c1ff4705888e0afc09746aba6260e34a8f86c68ca3194439094be8ca34574394918a8c8328b4538812114d1180e3e8860285030a04989460395261f14547422b845601463e38050845708ac0894389868a4fb21c3c34519bd0b6e128826b226508ae11581010c061b6c1c485b50c46096c11d82db0e09076e1b0849f0902079415c81da845708ac30181010c7a0a341b2806329ba188c2da823b0c82230c462886510121f1c3558651243e1e1a115c1012aae14e43e983870fae16d411586030c821f3c46146c98f8e1b223ebc7c71a4d1f3e93c8a9a8f9b109ca2047cb886e11023cfcc211a6509d623e82b91056261a0edc1db09b61b8402f805b2465076e1b082b9093e12040f189a105f2165c05581db08c20cdc06a82748f0f110493d8437087224d466b4651a4f61942386c3e900a917763bb8b4c8a4f05540a98773169904063e3805102261f0c28a823b0f0e04043cf87c700360d8ca6e8a470c061aac5b688251012226c462870d0c06177431285270daa349a3cfc01b0db5015e20e846b00ad1e1e3e1823b0a72006c36d86290c06096c3828807118e1c323abc35104b51b6e3e386da8ea32cac36a8b7e8e9300040ed41018f8608ec08047438f8e1aaa080c1010e6f1f4c3e38c788e271b44a11470d8b7e1902268c4d1111504063e3810100a11bbe36a8d48820314543e3839100361f0c36d85390692029c24d863b0dde1aacab18175043a0ff42b3814f0202096a377c0a716da2094403950104b50e463e3801b07221b6a374c6250c811b7e3e98cd68db71f4c61946c98fa63292355c7d3161d1a9e24987af2a551a760538a968d271f4c69346678cce1322347c6cd0da22cb20dcc41d0371199e364846087172bdc56586ff16190e0659886f316750dfe004873685b30d5416c430d84520dfa00ec23900390416082830c835b0e041c54189831206b2194c46d065110462128410859b125c166465388ca194a330c01b00c518fe03388f08b8b4a8c15c849906be52ac23c870c85030d7c140452b845e14aa299c2251e05148e30386e88967046c641445f98621b34619438b8716312c1aa8bee87170d3c1a48c0887030d6c1a6835317e50cae0788fa683b70ae40ed42bdaa3a0c6a14fc027070252aa148cd4f24a9091e36d86dd011107c6135914880371454a09801b0a8e044e3ee87c70fa6352200dc51508f214cc00d81f1097212dc226844f0906126c24b80dd05221734795825b0a720e2c22f84f9048e0a7c0b281f90392044a14fd1990206027c31f897304261b7c082429188f212dc24b849b05223cac2d585390eae0caa148c4b908f212dc24b843109360a7c284850704b60e2c1488d670acd0a7e218825b07161bbc15e8d67053d0e2e12d85390f8e1f4c63c8b0f0716345222fc7c700a50cc62df8786865718a432086ab0d2e0cac461815124f21d22195c6972ab6323215ec6930f0e0d2c06690ab213e1bfc1358a6e84b71f1c3e98bec83e314541b2863d0a99006e28a801b01ba1d0ca3540518fa6345200dc5150e86006c02884b908f2510c35384f511a1014628a8743003611e4a2185330d4e000c2e6878f0205006e028801a82f7165c23c8dd90965006e3a1851508f2228c3a186f101be1a9c00d84f502f63f64396850705f61694034951a82f7145429994dd259e16942d585c51d0214e43a8869c803714543a180df297211e429984b90862006cab5919912e6113c396891105f2096c46593330d1e199c19885c50655006e06f872d0a2a126c31d822102f6006c3a1879f097210c438f94b90b2e376415e8a190e26096435482fb013e011c28685c52a72198429187c708be2f440f88ab68cc31f1c528866114c91e7e28a87430a6653743cf47c38fa61f1c54947518c52190434b88c324f2228498b87510fc630f2353d2a50d4e4e6a3cfc6f10a721d5c314869d0b7e1a5c32088c324f24c5c3a4cc3d094e311234ec5390c521a4c3a4869d067220c43f9948f0f0f1f1c54047518c521d423abc6050c061f1c68a46ab8d561a5c349475186724c5c61d474994f21ef453d45678f8e159a3a1c51506ca037a19ac1c50382013c0b241db84ee0cd40ed84608e6f00342bc461d86be0ae423c861c8e4b01bc972471f804e25441c0c6cb2ab90cd61c0827906691c5e3af8b728e1f033458d470d840a0bda377c5070a0a25ca376c5e50bc61682373c64f25611b7e216943a8823104420e8ba08ca334543288ca485770aec04e46dd808200f42bd46db80d201b4a5044e789ce01ea35dd08f22be03ac7d9457d935a15f20c0d3871b0e060230ec69b0c3a0be2141c283235a4774145920c8cb7032435d405380a6032432d405396d6033459d401b8036003447280528cc750f417e4291a2fe45241489156830351c40c045bb83b21a04286429f81023eac2dd8f688497092c14f86630db60a1c7e685691fa91b6e7e285691f790a7e14f8293234646742b4919a84973f8436d824b0512340a36dd1ef23d215a48f346d7833a3e0a363c35f057211e4a54869a835b4e0c7c18fa7035a3eaa361c64b238d17de2fc85f68d77032c62f468383ce4bc2291c0810d050cc6aac86c30d76) (ReplayFast.packedGroup 6 0x17e400805f071a09dc13c800b0aca197c39e405b8572127426d805b00bf0d8415c849d09b6200413c874900be0be2103c6f717a107c6223851282271c6c255410185720d7c35540518bfa03340648b688037145408981f1046e006c78d88428037006c11b822f020210b4a6086da803707c411b8477045e040421693a10e6e006c0288207058a089c3a1823b885a11dc09994e721ee14ac0e8844d1df908de36481f1822614540f8823b0f8607c411b847b21ee08bc12e83850a721cdc1988ccd0d12018c3bf94b10db6096c1b387b4846f07c411b874283e7032c1d78d5483e318f414681f104ba07cc28a941303e107ce31e828d06720e243a187c3076207cc40488c50c0e16fc37443898e86018c66686db0a720ec406587570f210ce63a186db0c460ef20f8c1f10a290b6e1c48824845718a429741f18e6e07c411587c3070a176c23d83390d1252c487b825b0db60cc41b382da8bb70ce434481f1237a096c3a186db0696094423693f129f90ce60f8822b04b614e43e18339019220b4418880910ae198436d88cd0bb61d0ca7483308cc311e41b2866128861f4c19841f183e21f0439b41f1816a07c23e0c1f10f8253749628343013e1b6c12d83b108d609441c387f527591f060f886db04b614e42358251067220b44268e9b070d1da66b4945b1cdd07ce30394fd1b261f020f8c7430e6e07c429c87430d121b6c3b483b083e30ce441688091b264f6c3e181f10c0e0e1419c882d101207ca40ac58700050f3e1a7835506b22e12107c0fd079e083a2d9c06903050ef62d983bc90030d8495941ffa70247e40ff47e782ca53b400f42d5868a0b523dac25104d61ddc8d242d584a20acc3d6848b06e6100416a87b528c51f4e20087d28f8329643e08a568fa7124441544b38c821cac259421b8ee61ddc6584107820e086a395c119023a2b7a34bc7ad0ec251f2167c841059e2cda28fc37308021a5a1fbc37307ed089e113851e8d2f123441a467f8d3e2052306c4770fcd176e245883c8ab7183497942e780020b9a26bc22915350dfe12c837e897b1cac25e40b188f602c21f0c737186901461c28050822304442ed422b831a08aa15ec35f07c107d622a82bc83e7174c26b81f303ea045404f855b1bb619fc34b455b8ba6376c754855b0ec91f1e0fc9287003d1e2e3c580a08e9b34b46b794b527023c5a1c0c61f29250b3e420838085970b2c82682cf20750b2e8e582cb241d15c692290f10ae2496236fc0cb19c51b5e3678d148d530dcc200880089b313642bf926b009d1a7606981f88d2f3af496c4323864604ac0ea46938a1e23ea1fbc4011bf10fd621583f507ed18a63b9877715b917763b985dc826f04dc313c08703b11816a0193b30a19147e28f8dce88bf117c60c46018d3a3eec593456788ee4e82295d4e1289a552c7a1818a8a474cc4a9445218ee62eca22ec19d290d0ef6349852287234bbca0043539fee3e642c88fec854b0a941549166863b0d4c5c7403f807e0ef20c9c1930dad04fea08813f06750c1e3b9830682030e14080851508ee533c089413f866e4aac95486a908b904063e1851508ee0c740288737020214e42c2818502a60374064907680a3018c00dc01b0e6e04041c885388037210c117813f10861cdc028801b289a18a43a185210db504fe09f884286631f1c36f41f18fa6189a09fc22f0e6e07c400d83310d2e181c09f86da8663006c36d83310ed204fe295813f0e8507c600d85670d2e1814300874d184607c469b484586924dda421c1010a71210642086ff0dee2e02420c84116d507c624986ff03e1210637a8b66907b0acc1a292a68e9b18143008d168d272294466410182021cda312c6572795176e3a683828b6b02940518bf48203040436445438eb22b4a193c32708774b4c9f741f186920acc31280cd26ee150c42c85db113a1ba20bdc77308750406080887d0a2904060bd85150f861f1c3a184770c7a359c0809563084e159c2eb825b06ce1b7c11d81f08a3b1ddc6604101820202c630f93f90162080a139c77719ad05ee1d8851d0f8e1f0c3b482370c0e044c06681e50c7a0a3436d849b0cc20d9437185b504b6487c0bd86e90dbe0ac4461885504e5147611587c287631f1c34943098efe000c61f87770a390c1e1d8877718050c1601d9372841b077c0a88305041a0c2418394d6907729b45468779150d19b6336828f0552411a41cc41b212d20de14b9092906b0564728821490570dcc1358db502b23942410c8211f8a474c14b91a29043208414582a31fa920868fb82891ff520768c08faf0356438240ad0df21a2067c7c1481380ee060a3f0cb290fc22cfa276c18d09d9203632592a91c6d1fee03a81d685a712543b982d2872b11ac15983948ff31dcc16b47f18fd6219c2a042c788d6218416387ea8fdf0d749a547ed8fda06bc0cc8f9a8fdb3fa40cb91208fcf109c1bc953d0d7a552435089128fcb316c1358bca874331cc668826b17cd022e1d087e50efe022c66847e58efe4e4c00144ed8b6e13b23f1c0150012382a160c2c125691f861288b1e887310e49dd47dda7be0fea263d41f261e085218bc3730f5e0c5c40687b910d2525a1cac6ff10dd0dd61288bae85df127c9754117822e131c177837507290e5e23693190ebe0e5a399d319115a1cca3ecd4ff25fd1f5e41682148f0f))) (q (q (ReplayFast.packedGroup 6 0xa3205ac023039a097405a82370f7a1f44651423799421f1465241cd816a08dc05a81cc846f1f5411b41cd8476321a099c639067d02d619c8619004602d412e847b093246449fd90f7282612d409481cd0aa617c42a28132869b1e6492b423f99a61f4466b413383c61c147a18e2308c23ff42bc92ab047d02d619c86190b0a02d409981350ba24b849da8ac70c8e17b42bd852d1e86552c0c5850103a504ce19c80b5061e04cc3de87c9069904ce1b387d519ae04cc5c1436796aa32c46768ce50196131a100c3670faa104a05ac33900460dbc3ea875b0f7a02d497093b5181a027c100854919ca1a4c66d40b586de1ef43ad87d5067221dc30c876719da2d5405a85af181a0dac5e0436f8672152c1b3436b83fe09442ea91cc86cf0d9c3e287c919ed0d9e67d87df1a910d366578b53080a0dcc36f94bc8403127443b8619026a17449708201276a111c32385ed0af61f6c342876525560dbc1c6433980460a3412e8276866311bc30786d51e0e10fc32642d9909a0b6218bc01b1a8d04ce116870a8047008c09994f9038630e43de8c36838704cc01181c306621ff40ae94f929d21ef418b4331804604cc0e194e90ffa0574a7c8b4118fe0cc464b4317968632641988c808387070c3ea81c30266008ca7c823b8f7a32220e1c13329f2008c0e182378f9232920e1d4f9190d04ce0998159803614c2099c02302b204cc146849b29ce06b600d94448267006c011815903861614a1582150efe0a340d68133085a005c66794d90e122f920d6c01b193e18b464880cd0359070e00d880b0e22030c2f186212512327c6488773092606b637f87bb120e215c3f9884526ba54345fb41598036008c18b81590ffa06b42c28d43046e08ea0d6c01b06ce32520acc15903861f540d641598036056419c8b7a862f53a414642458036514a0e1c01b048a056600d81590ffa34ba0acc31702b2006c0e14159803631f459f928d02b21ddc21c834c848b0dac23f8389048a08b41008b6e8713006c72b436b8036374a1b3c01b18fa0cc459f4317803633ca0e1c107045a2dea0d6c01b169e0cc4655415980365412083c01b0489008e011838906ce05640ae8417026a319c3e48c468047008c18b87610ac60e241b3861902b2057443b8639070a16143b38309082e0dac2ca81c3039a4ec410e84431c4615240d683af09524812011c56306ce05640ae88770c720c5c1c2810700450e5661086cf0d9a30421c4c3890b0a05641b3887702ba0fdc1c2877f0436114420b81350ece164c6768ca7180a33747a5839488a305641b3887702ba161418b821b0efe0fdc30c8639070a158c3b08767082e0dac911845103590dae30c815d0c720dac228c59503864ec410e84430a92388a20bc6190c724cfc29f926c87ef056418b836702ba21dc31c838500464b84083c5370026059c08380730faa16143bf87670b26086c89892530b12175492f43898faa0c5a1b3c01b062e05641c28585051a558c3fe899908561d9c9b8821506ce47f43de83a0862f05641c4815d062e0fdc62643af989e1f146254389803631c418bc317061e056218bc01b1e7a006c0ac83850b0a09dc6798d4708f61ff4344956329ba43dc3b9937109261d9c61683fd13320d0c667846b05663d2c18b8be4861f17542ca415987121f540ac854b082d09d63de8cec816b182c2a88619090249b408a80b50c5e077c66d85af0d2e143c6724159882e0a3400d83891c5e006c3fe838507121d9c9b883af0b0a53a413a81590efe022c10a830e84eb006c63194f5198505661ec801b02b2131c620415988f60e142c2877f042a52c413a91d902b20dd600d837487b3006c06580c918b50ebe00d87fd0b0a0d949b88767115e1dfc045821524460c3e07680f301ea433c83a83af2001085600d92c082b312440ef846f0f5a05641b98779042a536c4168831105e1fac42b8869061e0f6220bc4170712121c3de8c76882f0e2420b848724b5105e20b84510711121e3e8838888a31ff43e884510f7a34d2228c0c908f6131c87b8cd2882f0e24209c7d10f7a33e21d7c06726c10e261c483af07ef1f2463c43af8712119420b87c917060d361a68487045a37cc6e74389875e11ec3fe838918ca2ce432d90f7098e310a1c4c389075e136c23d851501ba43dc2098b4b16d21bfc1fb441388f643dc24987af03be196c20984ab08a20dcc10a94f7183912ae65f84ab1801104e23d90f727f61ff42c280b506ca1dfc25c81c10a2632e465f84131989145600d847b16f603240ef8515185a43dc66786a70fad145600d87fd1a5e0d9445784c7199d144e0ac877920fd0dd61ba8bfe89b7136c2a2827689b70ebc23d838909b631d459c90f71886196c3018c5e89b70e241d7847b09b62dfc37a90f716960fde1fb8b2289b70e241d787fd08f6032487b84db0a26536c65c8413197d144e37a86ff1a45136e699946f19890ebe1c483af016a2d4c6268c0b01920d2415987f919c50ebe1c48b53189a33641d792e11816098c67144ab8ee60ef61a483b185660b5a1d7ccd919d618242c68ce2871333ec23d87fd21ee2e0c63c8d370662335a19ccccf0663032426343238036348213bc01b1a8509d600d8b7d18e60e845f38cd10192147a12dc07300ee4fba11bc42d2981001615c847d04ea001417b422f8a760c8a113c35b17d5) (ReplayFast.packedGroup 6 0xeb2056c1e903ca49f421880ac81cf126422484b6804f112424c80e70962039c01386cb08b611240f18243024a0be49b98950824b10b4a09825e81cf0d8c13b85f30bd6175432340b192b651dc2d440ad92b6475c2d4408f88b200041da401b914610c200bc15d01ce006c00b85a7018602c40be849b02ba11ec13b84b7299e0d0c28a874309f20c5c28983a109160acca7983d68037006c056403b8696188a01ac03d007655ca00dc303002e169c24d863b043a05d4666847b03c622a46fb8e89012e07f410193650bd20ea425a401782ba018c0118017011e049401a87e10a621a5c00d882b019a0ef203ac3ab03fd00d601a807502ba02b406680b58f7a1632056c08f02ba1ef43ed407588f6126c25b834302ba018c092808f05a200d60318023002e04f46f58125016a023c24d815d08f637dc2f1821725864fe4097851306460c9c08480ad019a01d41d080350b6104f6a6e93ef01860494047801700c6008c0ae834304b604f43f085310d2e006c1d8882a84b74fbc09280c3011e005c0ae87430ada1f0433082b310ae0b5a09ec06302aa0d0c9f7849b011e08742f192c326c601c421d80c3002e0574ab183fd04b604f4161862901021dfc9cc413d874204f42d842c38ef21bfc16b843f26bd096e2a887e5027b02047c9412582ba039e3448276811f023ca6e40b5802e018c011849b08f6265c43f93ef0a2e0872047c3630249005e03180230936057423d80e727de005c10e85e32586010c048812504b6076c04780bf06c63c2c2eb813d025a4e0419788530ece1c0c31785ad016a0e6a12dc125093655ac0ae80630046039c9f7849b043a178c961809101b601c4380801709ee096c21d85f1018611ec0f18f430586115425b956306860f8c3a682d10d2e13e435583170b6216dc3ad808104a20d4c2ba8fc485a31ef43b9858d0fb60ec432f42c388c20fec28882c282f31fb48b4412582ba09da073c0630046126c23d81e302f2039c9c885e30be24b0c9fc8043024a024c23081e10969039e031802302e605e429a86fd02ba039c1689573097e4e242eb84ed0312109c1cd88530ece3fd40d190f285a305e40b9853502ba1534437800f02f2039c03180230dfa126c0ae847b0bae13b425b83212ac61cec39c94b109de214c3b383e51fde4734833925905a2188a437c49b2ad605e40b9853502ba15321cdc5d709da214c1cd413d893611ec0f1886f27220874086813d08c217a49fc486f893611ec2f185f10d064fe2432c47906ca3ba242ec56d0a62100c295485ba8364af42e04859a2fe16248bb40e19f4a45144b98289226a50eca1c80e1233120ee0c681eb28d9006e00d883a8df3006c37c485780364e4a3f2c01b0fc90e8600d83a08dfb006c37e43c380360f0a045c01b0115214e00d9370908b006c54f4843803653ba420c01b1bd120f600d8ee0906b006c9654833803628f2415c01b14a91fe600d8a068feb006c5f847e780362cd23f0c01b14c11f6e00d8c708faf006c68647d380362c1a3e1c01b19f9170600d85c08f83006c62047b580362b6a3c8c01b18f91d9600d8cb68eaf006c65547498036333a3a1c01b19a11cf600d8ce68e6f006c697471b8036309238bc01b16b11c4600d8b468e17006c59f4709803629ca374c01b17ed1b7e00d8c8a8db7006c64246c980363272355c01b193d1a5e00d8a8c8d27006c545466180362ffa32fc01b1859196e00d8b288cb3006c60d464d8036305231ec01b183d18be00d8a4a8c5b006c5d3462980362e62311c01b1719187e00d8b1e8c17006c5d7460980362f92303c01b1579180e00d8ae08bfb006c58445db80362bb22dfc01b15a916c600d8be68b2b006c559459380362f122c6c01b1a3d15ee00d8af48adb006c65e455180362f2a29fc01b18a514ee00d8ac88a73006c63445378036316a298c01b14fd14be00d8b648a57006c648452380362dea28fc01b16f9145600d8d0e8a27006c63944f9803630ba273c4e719450186238806089cf1ef465042a195ca029466c429585420a548d14287a3ee474c143923489b7173c2bf44c7a4560a2c8f444ab8baa075a254c4a9053a0a8c6b844a99b0a0a6c76144938b621eaa02dc6cb0dc2009c02d4487a1fe148c8444469906618d4484445188a22a9c0538aae88a3028caaa443988d214ca195d151065640aa148c01b16fa0894584412982520a4220bc01b2a21104e00d91651f4e43ec0eb819f0df900a601489610005101600d8d0d1a3e351c1318c7087ef0fdc59e875916810fde3ad8716875f455c3ce915887133ecc8c6918526764532148cfdf215a03a435d41f183e20a421b7c61900460daea48806285230a446a792350f2e499a0f8c74f117e353c92b87a1246d02b630f80ad003e07c41014367803639120e6c01b0fc1059600d8c0681570ce4a09802300c607340554127824e2f643ad8ba4824f1d643af8ba881570e24093833909f2008c0318ccd09020dbc79586e704ca09dc1b2956b089a113c17b80ab02ca1f9c04280dd09cd04a607a80ed1ef9049e19c84f90046018c666838906ce04a41b58023024e018a1c4c0230b9a018a1b7c48121ed0dae00f80dd0cb10d9e29b848124da07f42b68576867f006c6388d471a3e3b849a343398046018c14681cd8b9618dc2a940b5a42203d47fa4023816a008c75c80b529f2)) (q (ReplayFast.packedGroup 6 0x2461ec87e7019a14ba03fc53906921c6a022c6090e92033c3498277051a01142168567062e1f6c3ba834b067d011613b80cf0d260a343048749081e1b241b983170eea077c162836508f202ac3e9807f09320ae416383970e6e045c088804505f2159443284bd0dc2361c18d80912a424d4c019804704ce1dfc9b38eda84cf47541548fc6808b09dc0678693051a1b243a483170eea077c055807f058a1f4c1b2847905720b1c1b98609081e0e5c39b81170222126423681dd091e10dc3fc829f04ce011413286650c961b9c71b80a10de2163431887bb1206241443087eb10d2523436083d50eaa1b6413684ce853f12641b294ab0d361b1c17284bd28320dfc33641118572126423c836512760a7c08894ab0d361b1c82a93a505c904460268267008a4dec132864f0dce3b3c23081111ffa0e0c2c09472853f0d9449d82b9093211e42b28e7510ca46dca398782822f0ae424c847906ca093c17c856510ca12f4a398d87053e0c6ca9084a908c215e43fb407f8d92077c05587d308da0774146847906ca1d2418b8775091e10dc1b986090ff21f6c41e834b0a821fc4433886b05620ad415b880910c2212403f824f10ca0bdc3eb8d87088209ec112930723ca148c666899880ff11b41b9840f291a0e4c15782ad0eba1ad403f811683bf1d2436483170eea123c21b8373051a182432f846b04a20e9c3ed82b306ce1fc405181df0fa6005c29143a78c121b2432f825106a20c5c146874906c615d41d385a10fa611ec3fe94b10ece214c8da45a18c121b2432f825106a21dd41b9840f01460e5c39b85c7005646b4a8a91b70f36253c8da45758c121b2432f825106a21d2418b87750b0a008c3bf87d3236e028c9c0905486cf15041c3885110d5026e04d846082cb0d9c0b24457817a40a417ec43d08ae1932067c28d0b4209dc0678522858f197c04f80a505fa20d43eb40cf8e9206342e186c9002e1f4c0ee86890cbe0c5c06787db0bae1632067c6890bc206342e183630e920c5c24784370cbe1b242018373002e1f4c08c81dd0936063404587750c7608742ba814f058e033a2f0c18d002e10ea2ebc631091e1bfc353890328b1170e00b843b020d0ca695d83288b5b196c00b82d68b531c2c00b85be8b4f115c05380170e2d168618b87490452041c49c86c8848b091436d458f891a077c43682b1288d15d608c80a321b24ce481445558f7a0c8a1b0c36125b505ce24f840d043a05cc2aa45258a1e14921c8d54911e504fe1c8813e8a4f149c9ad42738ee609ca2a6cb1502422a5229ac7c50fa22e0a298c75f15f914863de8afc8a2f193cac145118c4a4fca276c75b0ebe34ca160c33705820cea261c70b0c3e106441944bb89ce2c841288b2a89671ef45ba445f8cbe11763de84f888b7116c22e8b91178d117636786cd1711116e1a98b8f0daa2fa222cc49d0fb9115e05380a30bb50576162815c88ab12cc3958ace889308c457887bd15e510fe99a8646887b029405382d680770d2401d443b8fa608c434944378f5e1eb418b44238bfa08c434b428b8ad6216a144c28b1eee428c14490988517108c7b6828b1ed5108e1518836840f1bd4103441197362f3437f8bea86f70dec1a943f19cfa50ba1f2d1831f62067c88141a1a206460c0d09168877b0ef40d98199224d0ef6917819b22410ed6211858e8357140c0d58fee87630ffc9bf8a68875b161c2c4912c875747bc1458286874301941cdc7770a4106d66808cb30ef2341a0d5c1a703623e1c7c6828b1f09064634f8190832b06d487f41918cfe06540c881ab21fd06567d581951f210dee1bd8c550dee33fa1bdc6f50de631421a9d40f1a21086e37a86f7198105ee0bd821b19e10cbe3b984c2865b1f4468a43278fa2349a188c7d10f8a349a16cc6150621084631a84951c36084216bcac10f7a2b0a168d2030ff64f220fdc0030f7207ea161c39518450a5e10b815884b7196c11286068487165400b861e842f0d8c13b42038b2a089430f40bf83ca0c7c1bd80be83ff436c7d38901279d07f63e28c78835f201421e843705b1038e27d8faf2062038c84641a992fe06a43518f90835306a486990d082bb291c0518af2827b117c09e86d10dad04f63778d12824b2ae43678af081cf1a3c59386cf16b902c63a88b5a815b2afc3898aee804f054c0aa8b48800f039c0138325065a0d7c1b18007256e009c192835f015a126409280b100de36043bf40b1a5f204f412188ef016104f60f281e71d1a07f40f1815d035e090c477813d046217820fec44903c6115c96a41af83c6079454a8aab1b322ac20aec1e303ca2c945288b93156e24b45d94125815a0d7c19280270892078c22b81e51e6642f409292b72a3e019c3f180b10b860572092c5f30bf207a40f295230b4102b61b1835f065a0c94013845703d2079424c80ad000e4a5c1f84007824a001c0f185f30bd6079413b86470a0a06bc51986b70e323c9a0d7ce3f1cb636ac3cc82971c76398c25d8d62824b09dc1a181e30be617ac0f280c30c8e14140d78e611cb61c745f58b8f156a049459041af83c607942f08a4d0f8a05d61148b24815b009c21880ac82bb078c0f287e90c5e187c407860a815b009c192835f015a07940f38e8d03d249f40f181e5027a17840ae84111ae505760d781971c3d04f67258d631c7e117470b41258146) (q (ReplayFast.packedGroup 6 0x1c5a07bc48b232100461c386fd06860d94232825100c2005c0e78081019a4c540088831100e03dc04f91910a29073e5c481cf16310186030854b0b25073e0088bc880c30d94232838704a21bf403081cf0c0218cc18641cf870e1bf403081cf04a20d8c06e8365017a1a3423241cf846208a454e4061870e018422486fc80c30d9423283870dfa01841b182511aa2223404080bd019a0d0c7a982b3039e209440380fe839f0d9460b81cf05ae0e1c37e90a5074606a45fa92e7086d0ace1c3836304a20d9423286fd00c2354444680bd01023d4c06683430566028c07f880310aa50b45794251870e1bf4232836506c60d0c3e18bc3181e020412880bd15ce11c4051823108e62d5c6a8888d1ea509465e18017232203745ab80c9091d018632682fd0bb611c420782310232094416d8060870f152c3e183650a96193414886df08d6164c128846505660d8c1a180cd070e005c23d94b101ba1c5c6e890810d521d942158838870f11941b2854b0c9a0a4436f846b0b260944159834305fa0e1c4258855285a14521b5c61903860daa247c18d010208a4245d3851ed111ce06480f71a9a200c2ec874088cb152c14b43d187a22dc2226c4b316e5103623b842d11ad0f463e28b7483d319746f041cf88ea11cc16b41c988f243da0e2c035038a073c11681cf006a07a40e48999072610b40e787670a120d32198c22506610e4e30a848e83d308042a5803483cf07a40f381f881cf02f4073437f8a2e4f821a7d18506fe4412198c0a5019603e4401880524f2202415bc7cb1bb908b631b937d09ea3b7a10bc577292107b62f38392822f08b4112854106b22ab2067c0cf09520d3c5ca40cf89522ef201ac035017710ac14640a990b24402049c715089900d614682b7055e00d41a880a908ba011201ac42d055e516c198803504ee024c70e82af28b640e42a382fc812710b4157945b066200d413b80cf056e072410b82971bc609ac87391331c3a40dc07281ed022d00d621682af0392078c23d9573006a1ff49fc802328621d9c42985e50bc617a4031954b017646d41e8874b012612b4230433184ee1c5402282af08ba09dc38a8045085a0adc12881ac819f103415b8757055e10b433080cf06a209dc2168791055e19841fe8715008a1d6c19885470ec911363ea8044856f0e0415b4415870218221d6c3ad09f50cde977833687e31cc41f843e588ca0f92204c2b90e090ed61da864086eb0dd411e41c38606070a1e5c59b0795023e225808e841b122c10641f5889a07d21fac49d07e90ffe20a840917410ec61ff83b114891506571822516a114ee08392a10fd114e61df85890b0e446a1d6c3ad224a164492b4029805219ca291d117077e162c905451b857211e424c846089f7448c924858b249d13b633385fe89c314342a28680899f133c3878b12899f03240658b96887f18dc21f44c18dd6116c22884fb2061039e3758601206202c607380b088ff1bac09e903102bb10f40ae42d58a960a46148828d085a11fc5184291851a10b4260887d05aa0c0c2168291080913060838e8b04b50a460838e8b0f7a0a4203cc6b100f218dc96b415d82ba30621ecc5b507b112a61ab84a8897b2ef45da8b17178213045db44a986b20d2c625418380d2379c9ac8182891f191c28094368333074c0cc446588ca06c40cd8f9a88cb449c0cb8ff288ab0b3c0a98980857717d42ae82bb003d0cdea089401066d02a61aa83590c45015e054840f08da046411881eb05fa07bc411886300ae117a054c40f0232188c2c980a90c110cf6207846d023208c40f7882310360cf43cd82ea867b103c3ad8608837316dc0dc405b85721b8402d80d30679103e11881070d9208c408381ac876b063422a43818f7a16c21a2c345084a10842078a6a868b0ed452140998132146a156c2ad070e213442342ef8642119432d870b0c3e0734291834508d6125c23d82ef070e213c43184b521ee0ff4419875b0662015c1c0871688cb11eca6787e685df027c96285a685ab041c14b9349082d045e15782d7052e0c0c3e9811721ee10ac22282ef052e0abc16b811708560c0c1b4873b01ba141c9b741178b2a16fc128846b060601f46f181170f6a1da416a443788ee126c31c938d1aa255a4a67832109c1107e052945e881b1f543ef8044869b10343cd87850699103620692670f1e4952206c78d0f46497a1ecc43d15a10f567b3858b1ea106a621e8ae9014630420ccc1910df9064e4bf81a90332064a1e3c15302a22eb21d3c62d0b2a0f1c17a4397a01a400c2c4900e872717bc32343918722107c20c86da87231dc420a862c870702fc18f840d132d0dfe2c4917a86eb096c15787e886cf182420d86c8867f0d7c23c943f286619e41c842e591e618a2157c27706ca0b9423c836528861a2415782b105210abe344847906ca510c15742e5a98602aa163c107055e0ac413b86ab0bfa1d0c38a80450c261d6c14683290d2e333404542b7805e0112157c2af056217f2157c2af056b0ac428f42af855e1d0c158c7bd0f8a0112157c843108a041c13b8715008a1eb423a87bd035a0a341b9875b0aaa3774299882d0a2a202443087eb1b62534c15884f9049e219214fc4770f9909b60e680cb0aa214ac128865884cf13b427341df8b96074a08bc7b504d614ea088c46508da180a067c3750f21) (ReplayFast.packedGroup 6 0x804006811f079e04dc5f98351173504de1a4834b171d047e24d83431a8902ee184800306960e6a019c00d00660abc4204033801a00cc1a481588067003401d87f4801b00cc006827680b31ddc3b98cd480ab01541ab835906a2302202ac05506aa0d6c5c34055863a2ef2006c4a102d621dc019800d00b202ea006c0552826003202ac4a102d621dc18780330a8a504c02a408b901a50d47914055817a018c3bf805508fd00ce25083430066022c43b816b023e12e4344899900c6000c1cd8351060d047e04584a102d621dc01980bb80c61dfc001817b06ae0e6a045c5190066022c146880b02d202ec28c8033020e0d0c157842b07ea047c1e1822f0a225044429834e8177146401981070b5604dc0b4880b0ba602ec14682af002e0fd41e188530ece145c1d3916b04c20a648a040bb817604de0198519011500ce07a80ed01e614642a5803300c6008c0e68136806705842a580f301ea00cc28c80630046151c10a877f039602f40e6c2af0519072e2838f66806705842a580f301ea0d0c05984a10432034c06a8519055e4a8421583f52886047c28b936704f21dec0e581d1006626344298f648397072c2af81f882c3152c28c80f301da03d4250834301660abc00b92a100c604dc10c816108560fd40eb822f0a2e4b34182885320b614249b441618a8e08543bf80bd20d2408c1ea858909ea418209bc16102d2151c10a877f017a3d9c34e90168167152c146400d801a152402c800d0c2e0d0c31c84a10445003628c854b07321754099830f017a00346bc80d3043e128407980f5068607e402c92a10dd63d844c8845b06b202b4399879f0066136202cc0590672073202cc339019e03cc0768343022e09dc250821f1af214640698639026608740318059039e2ef45718ce106a218ac60482b9000a11f412c923f008e02cc17c813706a5073e28c80630c72128410e81331af2034c10f80f301da0d0c1aa8359176e2ab45c3862b0572001423e8259247e011c05982f9176a04de36586112996225c450948f0de24acc2ea8605026d016608b827710ee073c1ac8aad174610bc067851900c609dc0998d7901a6087c0798058839f033c08b851900c609dc43b81331af2034c10f80f309ce2b8c21780598e6601642e880330c4d07361ad8357046a2ad208bc117039a0d6c11a8aa0839b045c2a0808386b22c5a02cc05906b60d5c5eb405999d20d645dc402f8a521322016c0591f7200bc8d68083005a0166284805883871c643cf402d8dfa01640168fb8810706c489a402d805a13cc8d5402d805a46a427f8059805e5452016c02f09ba01f4266850d005a01640c691ad03862204443888b264a22cc3ff93cd010646dc35081cd0d7a4bfc8da85690b821e842c28589234e1e041f49108839b00bc26e807d099a14348d69325279a46dc35080590e5e1cd48d991b10d2a19c435f84e30b0a162488483ef232e09041498a0d234e1cfc97e41c3805e137403e84cd0a1a46b49db91b5005a06340e18735236219c4a0685630f1e4f448db41c38cf600bc8d686bd27c6195c8db8587279a224445985c10ac61d8a017c505235e141c27884fd1f7246ac8d4869100b219ac0e681c3031a175417883f9005d070e2838fb90dfa44d407780e90346065c81c81c3212907360e785071f7214148d782ab234e3f2471381cc81b7037406d806f2ad100be46f802f0d71073e8db85050f1a46ba0e6d09501d244d20e1d0e9001e44220bcc7ed02f23ec40ce9102833f2d343df8b4a82eb12b41cf40ff9f4e45940cf90fa81ef03dc89481971fed03de00181b103363e7a066c76721c5029e59187bd164900462a38010806b1a5c114851e8023152c14b803500220d94053810705221bf421d823105ae09542bd40a78a9600441b280a7052e0d0c22e89d104aa1d6c29540a78a960d941b184050cbd00d601a854b020e0a5c23d801700220d941b18343296203fc06680f701ba124431990810ea6084c39d80a721160a8c31140ff88f603fc37e90f70a960a5c07f86fd0ffa070a07fc0350a960a5c008834302ea03240e680ff010215420e6c29706ca200c4029279109a381c27c83d7062d05d60c680350a96041c14b801703d60d941a185ad05de169c12184c30b520734388808108d609ac15640fb80a61ef40284035802e0d8c01a80fb052e0dbc52e8229166103ee23d80fb02ea1bf43fe803521ee070e1b2829100220d0c38a804510a6274432c417581f600d400b82290a5d03ee01a836b0dfa08a400b8b6b0f7a2da201ac01700220d9401a80fb03861bf41148b1104c605d20e1c36506d6188c13185b081f7005c1b18297162608a4030c36f0df900d601a829706de1bf41148363002e2cec3de8b38806b005c1b180dd08f600441b280610dfa070c3fe806306d60a44a5890f7019a1c5402282550cc218f4374826b08021d8401a807d0b9a3cac39d8288806b00d46f1827d29fe3df201acf6d006a428207bc01703d61c5407b4061802e07ac00883650e2a08a4040806101ef16b4177825500890186066801700220d941a19191013e03ec4018805114221349ae8b2f07ae2e0a008c36506c611941c386fd04a20334030801701ba00441148717163246440408b5f270a1bfc9828f7a802309441b18061002e037423280cd070e1bf41b28343039e020407b864d0022))))) (q (q (q (ReplayFast.packedGroup 6 0x152c37e8055019e001411c82310452022c0e38066800b0a342a580cf00aa0ae41a18005002a18e408b401580de10cc146806f0a96001400a8345210d00160378433051a152c067805500de151437e834300fe02e403884a101aa034c002863f26a6010c12689970b92062205cc07f051a152c0678055057201bc37e8343038e41cc9988e8d00ce23bc05c80ff0a0a172487d8fa7054a0f1a05cc06f068901fe146854b019e015415c806f068603cc03f951f26623a344778071090252bc25f86fd0826064c2e784f680e301c4146407f80de03cc146854b00aa0b1406781c709420354069807e81172ab41ac8ae280ff18e42a286fd0686087404589970b92459405c807d0a121404a8d81ff22ce01fc8b140b98656010c0c4408b91de02e4195407fa91644da039c16f00e6162c2c890b880e7235483d40718a8a128c039406f80de056419c807f001a022c06c809f0a8a152c0388067002a0d5c1ac8ce115c632b409586331aaa184441890a91ae901be06c81590672003400185450a9601bc038877502bd05be85d90c30b1241fa037c06f06ae0d6467c4161948a0d2c52d415f86ae0d64656412b86a60d645da41178942363c11040f3876209c41ab83fe80cf019c1ad8357164103660ac8007067200342a58116811700340ac8007067201ca041cc0d0f7a302a039c3430a8a152c02a8117019e01c41ab835900662d445718cad06a612346aa8533105a118c44c92990d96107a038c117097a0d6c1a98bb1156a2c845e68485087101be0378bc10f8a2ef2037c7c9044d0056037835b06ae0052037c0330196019e0418b5080672edc1ac8ce0802b2f340658b20800f00cc00380f301da03d403f80151e9e403c0e285092022402a00ac159000e03d407680f3039a00cc033854b002a01fc006806f03b235642168545017a0af413d80df1eda3dec167830b044a2b2c1ac8aa88067005403f8ed7000e03cc07a8343001a0374a8f934f09324a84363825f00ca05642a5807f03b201c40e98f5509fe4ecca058f571eca15fc1428126802b00340ac801500660d0c2a5807301ba036424c8097011501ce1a1800d002a00cc9a7800701e603d4032807182b2152c00683431ebe151406e951f09324a841a186c70dd6097c3728f55053a116a019c1cd000e03cc07680f502b201fc019806f1e9e057c7bb80430a8a51cc1b8842d029604ac3c98f7e80df0d0c032c1c5097100ce2848159000e152c07680f500fe057c8548f7f0f2e1e247b88f7d085a502a00ac1cd06860054004803300ca530c0a54069a16e37248584067802a004c0fc806680cb073400380f301da03d40ac806500da019e0338f4e80cb01fc0ac81cd000e03cc07680f500ca1dfc031806f00d2057c7b985871efd01be1cb80678a8a361a032c16f1fcd00ce0e6800701e603d40ac834300fe0034033807100de01cc0eb842d2a6200cc0b08f571ea23d6c2c481cf272e3d541428fe7133201947b341cf9ebe13843ce8f64806701c400493731b0e11e406e88f30066533c9548265252907361b78158817754d40f8400782b207340018007068601fc00684b9085a071406e8103039e4b9c05d8062839f1d9c3c486ba839b05642a5815900fe1b9c854812b259a23dc03f842d039e04e68c287a3231904ae973877e800f0d0c00384b88133000c6be87970f2a45fa018d3310295001e0e6834302b21264950830300fe071404c8479057255ac19f82150c6e17dc0188767000e074c00c8973024e0e24871400788f20ae424c85f7038254c42d1831b29be26bc003851a8063026423c82b90686056424c92a12ad608542fb81c5039a01fc30a812b038204e40188573043104ae15c81d3284e363c026804705ed02660ac809925ce05642a58214813302640e2834309324a843b3812b03a2049cab291d712e504ae03f800d06863ecc35d80f11dae4d3c8194099838a07341a18499254207048fc821900621d9c7d986bb01e24f748194031838207141a1815909324a8403f812b0272080c10a863700621b9c4d793671cc6026435d42198686056424c807f0e9e074410182150c6e07dc27594a0842b018c3bf800300b20d641cd42038932533c973844700c61dfc19b802883a307141a192a100fe049c3cd827e839b0d0c0ac849925421ff49fd919104ba04c43d980ab0ece07140e681cf824e0d6413341cd8d761514986403b807618a41a887f482b3056413b41cb88be0d4420a417b85ae0d442ca415986860a34a788715008a0a340ac835107010566157845e80ff17542e6802300fe1be42ea85cd004601fc006823d020e09142ea85d30b9a008c03f8063001a08f40ac835705e60bd20acc60305e61cf203fc5cd0046174c2ea800d055e05ec03f81cd020e05641a481ca839b096c1a4841682f717542e6802302f6073c2e68023001a0d0c2ea84990a760abc2e981cd039718f40e582d6839f17542e682af078507361a885cd004600341a185d5093214ec2e985ab0c124cb41d341cb85e61ba20bdc2af001a096c1a882028047008c031416baad611e4227866282d3089455a402f812a00ba023c0470a5a4d4a05bcaad06962b12019c2bf057202da006c0330a9600320b0c1611f5603c4816416181ea03cc7ae4137a0b6419c3d4906c813318542ac94a1013217fa08fc7bf06a5033e32480ce801b) (ReplayFast.packedGroup 6 0x34e03e80ff033a0652067c229059d026e014809b01da01ca066c4712a15031e2e6817104ee0804215822d095502d605a8295050d03161fb87590b7102e641387b6816f1cd40b5402d816e00b4804892b05464f9482740b785520a3c14d9037200e4f9481e40aba9f202aa05ac3ab238102ce07b8002815f0ef40d0406780ce13b2056c6370b92191a04dc5390a45024e00282008123015c11280b0811702c4112822900ae04d437e40838886513a03fcfdb1ede3e947ca8209016101c62988ad680df18dc9f580190bf5019e04d85fe80bf1dfc00185030741016602c83c480b73f2caca4057815a0b5c368812480ab046c08e8a98808b2bf408c803b992e046c56b40358bc617949aa859e8067206c0dc4025802212e200ec1290d75006e32e8ffd1d5d00360088276800b152c2a380050166004400d800d08ae132c163400d8166097405980170a96006c00880050019006e0598011000a152c2a3801d00360abc012801708f652c43fe802d10a61d9c13690ad01ba547c9d0930d038a14f2012c2af0e2a02f417e8025006601142158367209500ce15782fd017a00d401986df0b26205c3ad926b20a500d615783750dd2188c27c8ccd0836018c825877313324152019c50f11f61d6c0d64025816a0c8a00dc01d004a11ec00d84b8803b487c00e80330562108a019c01d243e005c1588034803b0abc16a400d81ba02448424005801a151c2a581590dfa0d0c0028165243e019c01982fd02f6015408c846d03de209444d801d0a9600141a8845e806700142a5816504ba00ea00ec6230b2615446eb8608800b003400e85470a9600142658840800b0d0c38f800503b600ca002c1592826053408382b9068612741b0880102b21bf4a09800507220e34a8f9455086a0caa02ac1590dfa08c43f4868902f500ce24e84810572017a006c54b02b21bf402a82290066003414640558a96041c0198715008a00742a380b300de01542b687650a1e016c3e080572a9a198202dc54b00aa0d2c3054055806602cc00b854b020e1c54022801d0a8e015429586df0e16032c3198d55105a20c444c87f31bae523c374805707c21bfc3554057802e01fa02ac54b0a8e007438a8045006607ac059801700de01540ac86fd08060dcc23781070f5a016c0a88d55091a0834416882f10c22264434948d00ae0f4c134828505ca188a02ac5470a96056437e840306e61c54022846f00de00cc0598017020e1eb41a1871f0f8614bc02a85370c1e12642c7885f11ea5234a668d6b049e1b2c32c807105f501be037854b020e1c540d6804480df152c38a875b0089016e037805b00ff1264080405b8c3e0d442d640338a961c54022854702b21bf47388033029a041c02d87570c061b6c3ad832880b7152c04940338a96016c019854b058d016e2a581590dfa22e416340558f5a15b4295885d06e611bc106401d8de2151c2a5805500b6056437e806f04520072037c7e70696187a00ec06f069614fc29b801d0a25016e059854b00b501be2c9806f0aa101c623d8597057202bc28d82f904ca07d4327951680df00742d840678c5a0d44374401d8a1e007202dd41303950156059854b00aa016c265803a80b7005c02d40558166005c2a5805500b700cc163405786a215446eb859280ab02cc00b85470a960d0c38f872d00aa11e42cb92a3057218741ed4055802e05ec17e81590dfa0cf402b4033802e0564012c4230f7a10ea00ec6310196518425340158a0e4c02006c017056900164ca835706a2020c4ca8357004a00542b18067003a001400681e50686071c019808b00b62b941998147159e0ed43b08563019900ce019899501020d5c00a8067003a0794002834300de01c42cb8333190e1064236805480e301bc0128067038e26541ab801d03ca00141a1807f00b6338c19980710ca6321a03fc06f132a0d641ab8cf680df019c0f28005068601bc199805b040101be00a801d006626541ab823b146e208c40d811b0b7a0baa019c00d0df9009600680250c5e0d5c3844025803a041c0b280150ac6019c00680050722009413b81db0b2a10d441d4025820e0d5c04082770db6076c088860302fa124c031401580ce00740068005132a0d5c00a8165020e1c2413b81db07221b6c0408603023210d40ff4015932a0d5c037827500de26541ab800d121600140be8343000a019c037807f132a02041ac8357003a003403180330c56152c4e98015004a184c0ee85cf0c2a071c3d68639093e07942a28353014a49ec287881f104a21c4403889b0a9e03e429286c5018613342cb8221284e0ccc3b640258c26077431587ad004a15141a980a524f6143c40f882510e2201c44d855701f2107c29280c7018a1b4c268940c80b7127c22587b100b500ce1ab854b006501fe037899506a20d5c3de8c0c80df26541a88357181626541ac835700ce0074002849f001a07941a182b919ee01bc53a8081038e2b9464384190ca601fc220854919b101fe0e38ae5190e29d408c8639093e20944118807103606dc0a782210186152415080f880e31b2c3718cd9088249d420f406f866611f4698805b80b6165a033c0cf0a96210202ac5bd0f550076006800500aa2104a99826f003a02dc118816080ab0034002805502ca05340ed827680ab003437e82390462152c00ac055038e022a002c06f051a)) (q (ReplayFast.packedGroup 6 0x1bf42828005286a42a428484f302f606141f2809b130107d6114805305a616e20f7c00d25a1045606f938b08b102b608a80ac83db07d40f681ee83eb07d40f6921483eb07b4390926083df1ca438e921a83db1c643938723242d07ae197851c83bf2d2c3de8b4c83bb081c20841b1907e54d205ac225059d005601b84dd020e06c40bd81bf07de041c07b81c52546056405e8501002a126428494e70ece516c0e781c70169076e112805683a304940cf85e501e900de0438501038a041c2c2818d09ea14240d881bf03b60774920924922ee43bc2b580370b8222c49648811281a19dc0e88671238a51ec92583850416129482f41dd831a161408381c50a0206fc3d281dba44a489c914828b21d507460e892410cea49320e8c66b0cd2490a0d8c1070361005609281070ab200540ce41cf839e1e9c82c41cfa0c61e9482b41cd88b611448284137883e225c44f927910520ada05ac0b508a204da0e5c5590339071e0d4875f07b106f62ce81f0837305bc27986ec836f067405dd4ff069902ae35680ba804b02ac01241b383be0092037c06f004906c61168024835b0e4c01241a786de00920d1cfe70049068610b8024833f17ec012419da84e00920cbc3150049036e06d802480f301e4012419589c200920c9c1ed0049060e1e4802482f710fc012417985b200920b7d491004905ae26d8024826704cc012416592be00920b0cd790049057e0fb802482b34fec0124151aad200920a7d3b9004905366a8802482932b1c0124135a9f20092096d191004904ae43b802482534df401241258c6e009208bc643004904462e880248217173c01241078b960092081c615004904062ea802481f318e401240f78a8a009207ac647004903ce322802481b3186401240d78c2e009206ac699004902be9738024815b20740d381a31fe1016e01285e90be2016c323409591fa0f0203ac23100ad016e03a805b004a175428385cf0a0a1d9c37e8147012a02b470487991c2102b60d18e5d0f32399204ac7670129016e01280750baa172428385cf000a1bf410083210efe016c6b28d95046208aa02dc06300b602041cd405b8006068c0cb8e1500b638e204ad5ad1b0901d622980050402003425b40738b920092030c06d2851010e361934a805f20640de40278a6a498a006c00d0c3202b4017800d232201d403086fd27f6010c008800f002e078c03180730b9e02540578767029213bc1fb810b1f3a36449d38497004d02be008800d00c201d48c880730b9e0254031802f05be1bf430c800f002e0c84013877f015e0354256850701b103569fd81e307525342057c5f126fa358204ad3fb2322010c00b818506424d92039c063005e00348c8807505be0d7c03086fd27f6010c008800f08f6005c0f180af095a154c2f883a9274e1a0c124814900e60f740c240738aa617c400b82cf01ba037c9fd847b03c60f9403685090a024ee41d283e3014e01cc1d686b7054d00be00680610dfa464403a82e906be027c30c93fb0686003c23d8017005e359c056822900c603cc184834106f2109c28b9542805f003403086fd045201d41af9191013e0d0c007802f012a018c0798308805f003403086fd232201d49fd8619001e005c0f18497015a08a4021806302a600bc7c88d6502124d9440993a70b9e3ea41f688151f5500be0a9822912da13bc2e7802e80eb003403086fd23224fec0078017012a018c03a822902a603542a2938481ab3e4406b90b480eb004423d88d7001a186407a801103c6005c23d919127f6018406a8369008601d405385450aa61bac9869385081202c42f882c9071e4aa4994805c81eb005c23d800f001a4fec30c806101aa00442e780f5084e01d43b384ef07ee3f1429a84ba81eb004446b40af81be037416780af0212060c7f98fb103663fa2079c0c904520ddc6e7402782aa067c01340d99f2e3e7c212839a81ab0254006877f00220da424c8061002e061403193fb23221864a6880d501af15147a140d588621264007847b002e078c9a880d708120ea46b085271b2902563e7800c80c30dbc0064015837e0052017c5b721fd003e0078025800a09da00fd41301b9003e0308619015a003c00b847b003e018c040877f096e126406e84cf073642bc07a8002803f1514002801f001e018c040807d004a504c22d86eb0efe0e6c0504025831a00941a18005002e06140319191013e4fec0f19305005e154c1f28621059e1154114820f00f70a9c02887bf00a500be06e84ad000a010c2e781490efe0e741b484cf073637c49d34025a7f604b4218401f801e063400b818500c602048c893fb0086034c2e7877f004a007c3b381490a8a552c99884b906be049c1cd84cf219d0096007818d002e061432180d2803f4fec096800f031a005c0c280d30b9e16ac0128063022a01f423d801f0ac2141495584b502f2120c24c82cf08aa08a438387a52201007e9fd812d001e063400b818501a64644021861900fa11ec0f184f1096a114c24c85ff01ba0254017801f0caa09f403d400f810246449fd804308f6005c24b800f0b9e172403184b5031a109c3b3812726ca029c11481532209003e0408017001e08a4053400f8ed618648c893fb002e078c2a294b700c60204053815300fa16dc87f8e59092e06341ee800f216a3d0c9d385b70205034e06981b10cdd) (ReplayFast.packedGroup 6 0x13ac00f842d085600940a88199005a00747fe83a50cae053c00c402d802a266200ec4ad095e060c02d84610042504401692d70012361ca98814f02b6017c923803105da038c00e835f011500c632e94a4805b02ec312814e804b12b4257842b085a016c0c180150036070403b84e925ae195c9e28461004205340c5810f036d008604b831f01b5007e00a9411003607640eb810900ee13a496b801f03160524055401f892e0fcc22290f68037006c21584b909e6007c00d842b03ae05b400a802300c604ac24b8005039243dc07b8445017a1bac1f993ab27aa00c200dc0f709e6007c0028021286a005401184ff004a006c01a840d0fde018c0d8814f0062547c998802d02963b5a018c0e300ae04f4058822503f500b600a80232a3e4cc40a59282803700540118025000a50d40a8814d093605240b380630362010c9ea94e7005a0d7c09991d7009e070400d80a108b6092c0e18252805b0da4454847928720bfa012c0bd1b0e504c01a93630299008600284b9085a13fc07b80210cf619f433c814f005a12dc0128447101a4a02016c005002a008c24c849b01064a0406e80bd006200b2010c4b9000a03dc27f8015004610b435e9549004a126424d803501ba0d7405e91d70362053c010802d800e0732012c4b9000a03dc27f8015004610b425b81b1008611e40a780bd23ae001c0e68703038e24aa00fc015000a0dfa00ec6b3016a07da00dc059074209cc7e1824b0d9a06d200cd53125ad005600a81070032040c088855909e613fc04a80d50e8a057a00cc015000a03dc02d8107199a006421680252872069c00d84af095a060c0dc8203006a00dca6a8ec106d1006e00a80050a120064216802501ee010c3ec8ccd005a049c00e801f26a6116c00d402d802a00142848019085a10ac023802528721f6407b8ccd00621c0c061801f26a6071c01680071eb1011e35293b3279254c40d94025802a0064216800b004a475c01bc0f7020e069c0dc80bd09fe0cd2018c7d9004250d419d4025802a03dc6668034803b049c00e4021820a1c0c06280508033005408384f300321a840bd4019802a03dc6668035034e005400286bd0cfa193c083850903ae05c416880f7008606c466680190efa1e2a00dc45120e1006622d8057016208941194015834e001406380190036071400a84b8803700dc26e8107024a040c08885590f0e068c0df857c802b00640f381c501ee041c02d8ccd002a548405e828101f601a200ac019010e02140e2803709ba041c66680152546037415d80d51b9223dc85880e52165005600c8005002a0da200cc019085a006c2158007004200940188fdf0ece430427581648063041c00c842d003610ac0038021004a00c400780ef015e1d9c00e804720a500c68af87672182156427580d4804b006421580070042041c1d78019085a33340d380af00e208941fb4021803210b400d804d0856041c666800d02de02bc2f2806f00420fdc0938071044a140a010c019085a02bc3b38107001a006c09c80211ff603bc074906d008e4312010cccd00320034216801b009a041c215816f0bca01bc0578767104204e400284eb033e07040fc813b0a9a0f4200dc019020e02640d980af28fe01fc09c807f013206cc00c81070a1a10ac07b842d015e51fc9f5805b199a00140038025006212bc25681830342537c356846127ea04c41af82e105ba4e9c00d868b1042038c010939d0d660dec20881dd0d9a07f2098c0bd23f22084260403181ee026400c842b000e009403f81b3085a02bca3f8ccd00620072012cccd000a009203fc019085603dc2168099015e333400283f7024e001c098822500e2009606c847b004a388c007800d0dd601fa038c0710eb6150a098c0990366006421581070a1a4fac21689730a0612b48fc81830342537c17340998032041c286842d038216740e587670699006607b8019020e04c408881d9032a14341f5950880330014083813103ae16742cc813502e20764666812503e202641d980191dde055e013813b9c4205a2098c0af020e075c0ec810900b604943b3813b025a0094098930b02ae0f2c0f8413b8ece04240a5804b037a1432064c77f03ee0b3c09d848880a7014c06480cb0eea30f2101c4f302f504ee4c087770ee6016410d8c448223044409d8093085a080a0ead265247a1ea492e4199833207140ea4203835a20fa0cdc005064e349207fc0d301fe080c0cd85090f46447a101c0d301fe14243d1916681ff468407f41ff83fe10f40518af083ff10f460b405b8896016a0efc231154a1ef4551415582a605540ef41f98f321e8c87940b98c2602e20fac49508d223720f5c3a9028d058633b946904ad00c6a8f8030819f016400140b782362a62022c32502c100ee01d8385023a011201ac01f282602dc1f885090022141423c84ff09e600d4067806303ea16dc37e81c9036242a40a781ea83eb137c8c141eb8b5e07ac2dc844c83d743343c490ca8363502c97f842d0361033e0088343001a033a01ac12502f603d48548497006a12d2067c37b059e018c06790a903f20c24001849103d5033e167860d21ee502c37e814f019e16dc0fa908883f308940fbc38b03ee1f1457c41f78de61bdc56641eb845607ac05282250bbd02de23c84b7089e07dc33180b7008507de23c84b7092e12e4a09801f085a))) (q (q (ReplayFast.packedGroup 6 0x1f14049800701ee2bca003c0070dfa08a401580cb0c660344566941305ae291c1aa8213035e03f203fc0b90fa201fa015c31100561ef4042405f8c363eaa00fc017004d0016002801e8007000c02f40b9800a08da00cc005003100b6002802c816f001491d40b5800a0452013c005004d01d600280748167001416140b1800a1e7a033c00300cd02be00280e68157000c0b94057800a015a054c00302f10286002823e813b00143614099800a264204bc003271902560018df6811b00140464091800604a2045c0051465021e00286ea810700145bf407f800a139a03dc00506d101e60028b0a80ef00145864071800a2a82030c00506a5017600180f480b301cc0bf8122803b001400e404b88ee05d2024c0050fb1010e0028042807300e40b0403b844a04da01bc00508b5006e00d8346806700145eb402b800a348a014c4a10705008e25080be803f007c0118b0b0f8a2c3a011c023070a007c01d8767000e051c3af897480470e1400f803b1a0a34cc57e8bd904620204011401f870a1d9c0038147003e00a408c802b0eb6009405286cd20422f5c7ec8466805708c4237875b017100a600f87d115f5007e00f87d10f7a2c3200fc761023a11bc1c28767000e051c118804b00c601cc024401d8dd6406403a901e8007024c02980030452001403f40098642024a001c12500c600140198125012603e402c8037022e024c029800701f2125c19080032662547c477819103de050a001c037003e007408b81250126014c07c8009000616dc87f84552305000e0498321022e001ca09802b000603dc4809385035a04b49e740038126504c1908497022e00cc0928053000e06441f287b90006145c1f393e10582140c006933901ee1302004c093092e00dc00e8117024a014c003938b005201e40309429022a0fec0c88009001a230201bc01d0066024c003812501f200da00fc01d0066024c003812501f2007c01bc70d0309007e08b81250126014c003805d003e064403b8007006d007e02e801d022e024c003812501f2142427a80290efe4e2c1f384970642194475583cd0a22007a02ec1170126014c003800d00e20c840a3819109ea045c0498053000e00340388321028e0644284807d068603e401480a90ede009c00e83fd00660494049805302a6125410881f51e261c7402e40718066049404980f900b1007608b81250126014c00384b9001a007403888cf028e0c843bf807709ea00a2038c0930972003408b812500a6001c07c88e9018201940c4401d822e04940498053000e03e400e88e9030a01ec190876c803b024c00e8117024a014c00385e30bda034c03888d30dba515427a80290df61dfa02cc773002100ce092809300a603e40418085011616ac0438005170201640a984d7064220bc273881b083a00cc0dd800f1619022e092806301060214049805301f200145c08153019616dc0498007024a03e42434085800a3492041c19b0126014c04180cb010e135c41888071252024c0418085010e014c26b88310fe6188404580f71791022e0658137014a044ca474087824a018a042c0930106032c092805300c6135c418880712522adc096800f1abd00ce26b8153006620ba041c71500ff03e4013407b8bda0674280818880ef014c0a880110a4e3e4404083a080e303fc8b2406986aa0332008c01100a60554031401180a601a41898011001a3b12008c011000e00345194069800e06143bf8053223603dc038912d00d23e7c28387a3225101a6007806880e3142428280b280d303ac078907f0946408a023c047016d019648085b280bf040c2ac824680bb16dc68c40598efe033a029c0070df90146002820100a2001c37e84251c4101461008007080e109402880530f7a2fa2029ccf9000e1bf42128bea80a310843ef87c9009b00145f5404b8602156a023c11d0242289a01bc497243e4b440a34035850648c41df8429053a0eb2018c23100e10096002802506a500b63758d0503520e5481840258f8a0cb2011c359014a494467a401f84ce0a9c847401b800a0804003c101000d00562ee836c800f00540038023038a001407b8509003611e400f843d03fe047c0ae401f817a073a00dc0070a12001c0e2936b0036001446b835f21ee0054031802301ba037c3bf80c903aa42dc02985dc803b1114947401b80ca001a00cd065012240b2003c02d003600543bf8031085a00d400e81d3069a001c3129272800f005400d8025006210b4026802d00321dfc00f80072656486201ac4eb004900c600c84b8805b0064a784025802a006c011850d0032001425c842d08564fac07b8999004a126424d80df01ba032401683a100b215bc1ac84d301c100b600190cd01da4882012c015097200142158999004612dc2238479027e02f437580df03da01641a98007087a415200fc3a10f1e3fba00cc01b003203dc286801f022210b4a7383eb0b760eda00fc01b002a007c09581490ece1dfc1a6401f8326006c00c80f70a1a0054011801f0856072487b85bb03b2075c05e8d2d088e012c0b187c7013a03741928eef08a242ca00fc0150efe006c00c80150046001400e81d903a6143407b804d069a1a1425684af0306016c31292470e8e49cc230805f0042143402680f7004e055c02e828903b60d7c03d401d803606541a64019802a008c00d800501ee) (ReplayFast.packedGroup 5 0x11dc21392e303ca053424d8a3f00b600840f5400b800e024c0a880268007001c049801500160634480800f0206042c001806300ca16dc0088497002e006c012803d0b06050c477801300da078c23d800d025a1ecc07b80a7016a27d404d83df0a12016c09782e30069009600780151311006e03594550b0601040b5401780222624380806b0281003e0c6890101260054005801b001e005c1dc8011262201cc0124017800e002c0498015089a16f400d8159002e06341fb802f0a1601cc032802d0d6e029a016d12b231a063c87a400f800e002c226809300360564016806300620fdc00385bd002e002c03e80510fa2003c5514031803600b4005801501260ee4008402f800e024c0ac800b089a16f400a818d005d00b6003809300360564005844d0b7a00540c68073005a00be1fb804721e500b60c689010016024c00d801507724c4423b8073005a00fc1be877d09ca0742016c00b031a24049888073011201b40e8401b831a240401e814501b2024200ac093031a005400d8073005a000c017896d007a51543808dc8805f063400d8073000600540168093259a1a1c14f8dc8805b006c039818d00061d9a00dc0150a22024c00a877f0e8a002c0c695b100ca1c0200ac00b031a0054032801b0126002c00a801111ce1d9a00dc1030121005600a84f502c9005600a80730036009627a85a48037002c0c692ce802b024c24b80590ece11dc473842702ee12c4049842708ee0634006951b00365102008c011000e005200bc007001601f40c680710116020c23a80248017024c0058017005a02a4002400b801600b606b80908017002c03f80930936025c0a8818d0216000c4b6951b053e1352015c0930ece005c043802c8017024c0a680172a420634477800b010e00ac3b3802d81320f64818803120e100ae049814d002e54840c6815112da23bc24d80972a360104005807d053e265c039888d00561424017402b8126005c03a80570056015c058802d00d202ca017c087005e08c48c0916f227a40c42de80a3007100be0498087029a005c0f282d7005e16f483290f10596472c2b88f19230211440d28021008a012c263402f8a422bfa005c00b0126053403f85c501b5000623e800104b202aa015c5bd0989009602887aa801f16dc118811b005e156a003c00f01ee0184003802b007600940408225015200cc67a881f24f2129c0264033801e00ec003811b00650096007800700560cc407b8060801f003c07b80248077014c049400f800e089401580a500761c64393840a800f00ac0658093000e003c096805303de027c1148497063207cc0504007800e01dc3de8078800f)) (q (ReplayFast.packedGroup 4 0x64400480f703020174081844d0b7a00343008087003100360038009001a0174081844d0b7a000c005800103220634049815901ee06041af951900be08c4753808a801b024c0058159000206340048003032203dc0c0871f00b6003400791992a321c9428d400f800e024c005815903bd0036003809300160564000818d0012000c0c880f7030200340574009832e024c005815900120014007847708f202f4015400f80120004007808d016e0274021877d0699003e00780930936025c0a681e50006002c0c4800102b20634009861d0862246417f40138006002c0c48001001e01742f281910126126c04b818d00b607940a6802108c2078403781590012001405e802b040a01ec011804f09fe06ac2288037015a0072007ca3f01250026081805c800302a400080930016056407b800500fd0006049800902fa05440a681e50016063423b8427053e0de4047921f059a00a400081e907750026003844d0126002c0ac80030012003c009807115322a5435b875f01023e3c0248f8c8027001c00785bd0016000c11890df1f0602040398b1505e62c72007c0070126002c0ac8054801b021c00180750d5d002e0c6800b001a02a40a3400d800e007c049400b800e024c00f80a9012611dc0c68fcb001600349b5832125c500360c68fcb0126) (q (ReplayFast.packedGroup 1 0x61c086810f1bd6042c0f2800b02b2016c07980f7000a51cc04a8067282611dc01540078006000404980730021000e00380010126002c0ac8003031a) (ReplayFast.packedGroup 0 0x4980530126001c0a88001031a126c04b800300e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30409 : (runProg 6 (evenMask 217) (s30409,get4 s30409 0) p30409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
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
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h60 h64 h72 h80 h84 h100 h103 h104 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30409 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3366,Z6881,(R u1 Z3 1)⟩,⟨(R Z720 u80 80),(R Z4689 u127 127),Z7637,(R Z720 u80 80)⟩,⟨Z1415,(R Z5452 u126 126),Z1415,Z1415⟩,⟨(R u45 Z2330 45),Z6196,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u8 Z158 8),Z3632,(R Z7068 u80 80),(R u8 Z158 8)⟩,⟨(R Z986 u84 84),(R (R Z5035 u103 103) u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1534 93),(R Z5597 u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2554 113),Z6374,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u40 40),Z3881,(R Z7301 u80 80),(R (R u8 Z379 8) u40 40)⟩,⟨Z1147,Z5179,Z1147,Z1147⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5796,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2808,Z6576,Z2808,Z2808⟩⟩,⟨⟨Z559,(R (R Z4284 u84 84) u103 103),(R Z7469 u80 80),Z559⟩,⟨(R u93 Z1293 93),(R Z5309 u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2187,Z6004,Z2187,Z2187⟩,⟨(R Z3049 u124 124),Z6748,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,Z6914,(R u65 Z31 65)⟩,⟨Z776,(R (R Z4730 u126 126) u127 127),Z7683,Z776⟩,⟨(R u60 Z1431 60),Z5490,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2382,Z6252,Z2382,Z2382⟩⟩,⟨⟨(R u8 Z251 8),Z3680,Z7096,(R u8 Z251 8)⟩,⟨Z1004,Z5069,Z1004,Z1004⟩,⟨(R u93 Z1593 93),(R Z5648 u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2603 113),Z6424,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z478,(R Z4115 u126 126),Z7349,Z478⟩,⟨Z1178,(R Z5204 u84 84),Z1178,Z1178⟩,⟨Z1943,(R (R Z5831 u103 103) u127 127),Z1943,Z1943⟩,⟨(R u64 Z2849 64),Z6648,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z575,Z4354,Z7496,Z575⟩,⟨Z1341,(R Z5340 u84 84),Z1341,Z1341⟩,⟨Z2237,(R Z6042 u80 80),Z2237,Z2237⟩,⟨(R u60 Z3068 60),(R Z6779 u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,Z6955,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4939 u84 84),Z7735,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1483 29),Z5527,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2457 u40 40),(R Z6300 u80 80),(R Z2457 u40 40),(R Z2457 u40 40)⟩⟩,⟨⟨(R Z299 u72 72),Z3756,Z7155,(R Z299 u72 72)⟩,⟨(R u93 Z1083 93),(R Z5100 u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5686 u103 103) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2688 49),Z6470,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z505,Z4165,(R Z7408 u80 80),Z505⟩,⟨Z1200,(R Z5245 u126 126),Z1200,Z1200⟩,⟨(R Z2000 u40 40),(R (R Z5862 u126 126) u127 127),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u49 Z2895 49),Z6684,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z594,Z4450,Z7519,Z594⟩,⟨Z1360,(R (R Z5372 u84 84) u127 127),Z1360,Z1360⟩,⟨(R Z2264 u36 36),Z6092,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u64 Z3267 64),Z6800,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3564,Z7007,(R u1 Z102 1)⟩,⟨(R Z931 u84 84),Z4974,Z7833,(R Z931 u84 84)⟩,⟨(R u93 Z1499 93),(R (R Z5565 u103 103) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2519 113),(R Z6334 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3813,(R Z7197 u80 80),(R Z352 u103 103)⟩,⟨Z1125,Z5143,Z1125,Z1125⟩,⟨(R Z1788 u36 36),(R Z5728 u103 103),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2773,Z6518,Z2773,Z2773⟩⟩,⟨⟨Z539,Z4229,(R Z7432 u80 80),Z539⟩,⟨Z1231,(R Z5285 u103 103),Z1231,Z1231⟩,⟨Z2133,Z5968,Z2133,Z2133⟩,⟨Z2965,Z6726,Z2965,Z2965⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4594,Z7573,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1391,(R (R Z5406 u84 84) u126 126),Z1391,Z1391⟩,⟨(R u45 Z2312 45),Z6142,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z6829,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3397,Z6889,(R u65 Z19 65)⟩,⟨Z729,(R Z4702 u126 126),Z7653,Z729⟩,⟨Z1419,Z5460,Z1419,Z1419⟩,⟨(R u45 Z2334 45),Z6212,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3639,(R Z7075 u80 80),(R (R Z188 u72 72) u84 84)⟩,⟨Z992,(R Z5045 u126 126),Z992,Z992⟩,⟨(R u29 Z1556 29),(R Z5607 u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2558 113),Z6386,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3885,Z7308,(R u65 Z434 65)⟩,⟨Z1154,(R Z5186 u127 127),Z1154,Z1154⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5805 u126 126),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6584,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z563,(R (R Z4306 u84 84) u126 126),(R Z7474 u80 80),Z563⟩,⟨Z1315,(R Z5318 u84 84),Z1315,Z1315⟩,⟨Z2198,Z6012,Z2198,Z2198⟩,⟨(R u60 Z3055 60),Z6753,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3458,(R Z6934 u80 80),(R u1 Z37 1)⟩,⟨(R u8 Z782 8),(R Z4905 u84 84),Z7699,(R u8 Z782 8)⟩,⟨Z1442,(R Z5497 u126 126),Z1442,Z1442⟩,⟨(R u45 Z2386 45),Z6268,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z267,Z3708,Z7112,Z267⟩,⟨Z1008,(R Z5074 u84 84),Z1008,Z1008⟩,⟨(R u64 Z1625 64),Z5657,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2613 113),Z6434,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z486,Z4124,Z7381,Z486⟩,⟨Z1182,Z5217,Z1182,Z1182⟩,⟨(R u104 Z1954 104),Z5838,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u64 Z2858 64),Z6660,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z579,Z4374,Z7502,Z579⟩,⟨Z1345,(R (R Z5350 u84 84) u126 126),Z1345,Z1345⟩,⟨Z2241,Z6052,Z2241,Z2241⟩,⟨(R u60 Z3072 60),(R Z6784 u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3512,Z6966,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4946 u84 84),Z7776,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1487 93),Z5537,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2505 49),(R Z6304 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3762,Z7165,(R u8 Z308 8)⟩,⟨Z1106,Z5110,Z1106,Z1106⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5694,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2726 113),Z6478,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z509,(R Z4183 u126 126),(R Z7416 u80 80),Z509⟩,⟨(R u8 Z1204 8),Z5254,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u104 Z2070 104),(R (R Z5871 u126 126) u127 127),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u113 Z2933 113),Z6696,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z605,(R Z4506 u126 126),Z7546,Z605⟩,⟨Z1369,(R (R Z5389 u84 84) u127 127),Z1369,Z1369⟩,⟨(R u100 Z2273 100),Z6106,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u64 (R u60 Z3271 60) 64),Z6806,(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,Z7020,(R u65 Z116 65)⟩,⟨Z936,Z4980,Z7844,Z936⟩,⟨(R u29 Z1503 29),Z5572,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2524 49),(R Z6342 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z358 8),Z3823,Z7203,(R u8 Z358 8)⟩,⟨Z1133,Z5158,Z1133,Z1133⟩,⟨(R Z1817 u103 103),Z5734,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2783,Z6534,Z2783,Z2783⟩⟩,⟨⟨Z544,(R Z4250 u127 127),(R Z7440 u80 80),Z544⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z5290 u103 103) u126 126),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2150,Z5977,Z2150,Z2150⟩,⟨(R Z2996 u124 124),(R Z6733 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4619 u127 127),Z7581,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1396,(R (R Z5413 u84 84) u126 126),Z1396,Z1396⟩,⟨(R u109 Z2316 109),Z6154,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3320,Z6835,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3413,Z6895,(R u65 Z23 65)⟩,⟨Z747,(R Z4707 u127 127),Z7670,Z747⟩,⟨(R u60 Z1423 60),Z5474,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2338 45),Z6224,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3647,(R Z7080 u80 80),(R u65 Z221 65)⟩,⟨Z996,(R Z5053 u127 127),Z996,Z996⟩,⟨(R u29 Z1567 29),(R Z5627 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2578 49),Z6404,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4058 u84 84),Z7320,(R u65 Z452 65)⟩,⟨Z1166,(R Z5193 u84 84),Z1166,Z1166⟩,⟨(R u45 Z1886 45),(R Z5812 u126 126),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6596,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z567,(R (R Z4312 u84 84) u127 127),(R Z7481 u80 80),Z567⟩,⟨Z1327,(R (R Z5325 u84 84) u126 126),Z1327,Z1327⟩,⟨Z2209,Z6020,Z2209,Z2209⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z6764 u80 80),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3464,(R Z6941 u80 80),(R u1 Z41 1)⟩,⟨(R u8 Z788 8),Z4916,Z7715,(R u8 Z788 8)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5505 u127 127),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2396 45),Z6278,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨Z291,Z3726,Z7121,Z291⟩,⟨Z1042,(R Z5082 u84 84),Z1042,Z1042⟩,⟨(R Z1653 u80 80),(R Z5662 u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2617 113),Z6444,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z496,Z4134,Z7395,Z496⟩,⟨Z1187,(R Z5227 u103 103),Z1187,Z1187⟩,⟨Z1967,(R Z5846 u127 127),Z1967,Z1967⟩,⟨Z2873,Z6668,Z2873,Z2873⟩⟩,⟨⟨Z583,Z4402,Z7507,Z583⟩,⟨Z1351,(R Z5359 u84 84),Z1351,Z1351⟩,⟨Z2246,Z6062,Z2246,Z2246⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6789 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3531,Z6977,Z88⟩,⟨Z894,(R (R Z4951 u84 84) u127 127),Z7789,Z894⟩,⟨(R u93 Z1491 93),(R Z5551 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2509 113),(R Z6310 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z320,Z3767,(R Z7173 u80 80),Z320⟩,⟨Z1114,Z5118,Z1114,Z1114⟩,⟨(R Z1734 u36 36),(R Z5701 u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2750,Z6488,Z2750,Z2750⟩⟩,⟨⟨Z518,(R Z4192 u84 84),(R Z7423 u80 80),Z518⟩,⟨(R u8 Z1213 8),Z5264,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u45 Z2084 45),Z5935,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2947 60),Z6715,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4535,Z7552,(R Z612 u80 80)⟩,⟨Z1380,(R (R (R Z5396 u84 84) u103 103) u127 127),Z1380,Z1380⟩,⟨Z2281,Z6115,Z2281,Z2281⟩,⟨(R u64 (R u60 Z3275 60) 64),Z6812,(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3593,Z7028,(R u65 Z126 65)⟩,⟨Z959,Z5005,Z959,Z959⟩,⟨(R u29 Z1508 29),(R Z5579 u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2528 49),Z6350,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3866,Z7273,(R u8 Z365 8)⟩,⟨Z1138,(R Z5163 u126 126),Z1138,Z1138⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5742 u127 127),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2787,Z6548,Z2787,Z2787⟩⟩,⟨⟨Z548,(R Z4258 u84 84),(R Z7450 u80 80),Z548⟩,⟨Z1254,Z5294,Z1254,Z1254⟩,⟨Z2156,Z5984,Z2156,Z2156⟩,⟨(R u60 Z3000 60),Z6737,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z693,(R (R Z4643 u103 103) u126 126),Z7586,Z693⟩,⟨Z1407,Z5426,Z1407,Z1407⟩,⟨(R u109 Z2320 109),Z6164,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3333,Z6864,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3433,(R Z6902 u80 80),(R u65 Z27 65)⟩,⟨(R Z771 u80 80),(R Z4716 u126 126),Z7676,(R Z771 u80 80)⟩,⟨Z1427,(R Z5480 u127 127),Z1427,Z1427⟩,⟨(R u109 Z2359 109),Z6238,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3672,Z7089,(R u65 Z233 65)⟩,⟨Z1000,Z5060,Z1000,Z1000⟩,⟨(R u93 Z1581 93),(R Z5637 u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2589 49),Z6412,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z471,Z4070,Z7336,Z471⟩,⟨Z1172,(R Z5199 u84 84),Z1172,Z1172⟩,⟨Z1930,(R Z5824 u103 103),Z1930,Z1930⟩,⟨(R u64 Z2842 64),Z6636,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z571,Z4326,Z7490,Z571⟩,⟨Z1333,(R Z5335 u84 84),Z1333,Z1333⟩,⟨Z2230,Z6034,Z2230,Z2230⟩,⟨(R u64 (R u60 Z3063 60) 64),Z6772,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3489,Z6947,(R u1 Z45 1)⟩,⟨(R u8 Z794 8),(R Z4929 u103 103),Z7724,(R u8 Z794 8)⟩,⟨(R u29 Z1469 29),(R Z5520 u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2412 109),Z6288,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3737,Z7138,(R Z295 u72 72)⟩,⟨(R u93 Z1070 93),Z5093,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5678 u126 126),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2651 u36 36),Z6458,(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨Z500,Z4148,(R Z7404 u80 80),Z500⟩,⟨Z1196,(R Z5233 u126 126),Z1196,Z1196⟩,⟨Z1994,(R Z5855 u126 126),Z1994,Z1994⟩,⟨(R u104 Z2882 104),Z6680,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨Z588,Z4422,Z7512,Z588⟩,⟨Z1356,(R Z5366 u84 84),Z1356,Z1356⟩,⟨(R u60 Z2254 60),Z6078,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u64 Z3216 64),Z6794,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3542,Z6986,(R u1 Z92 1)⟩,⟨Z926,(R Z4965 u127 127),Z7824,Z926⟩,⟨(R u93 Z1495 93),(R Z5560 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2513 113),(R Z6324 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3793,(R Z7190 u80 80),(R (R Z348 u72 72) u103 103)⟩,⟨Z1119,Z5132,Z1119,Z1119⟩,⟨(R u100 Z1753 100),(R Z5723 u126 126),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2756,Z6508,Z2756,Z2756⟩⟩,⟨⟨Z531,Z4206,(R Z7428 u80 80),Z531⟩,⟨(R u8 Z1220 8),Z5280,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u109 Z2110 109),Z5958,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2958 60),Z6719,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4547 u126 126),Z7564,(R Z617 u80 80)⟩,⟨Z1386,(R (R Z5401 u84 84) u126 126),Z1386,Z1386⟩,⟨(R u45 Z2297 45),Z6126,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 Z3279 64),Z6823,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,Z7056,(R u65 Z130 65)⟩,⟨Z980,(R Z5027 u126 126),Z980,Z980⟩,⟨(R u93 Z1528 93),(R (R Z5586 u126 126) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2549 113),Z6358,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u40 40),Z3876,(R Z7295 u80 80),(R (R u8 Z375 8) u40 40)⟩,⟨Z1143,(R (R Z5171 u103 103) u127 127),Z1143,Z1143⟩,⟨(R u100 Z1853 100),(R Z5749 u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2802,Z6558,Z2802,Z2802⟩⟩,⟨⟨Z555,(R Z4270 u84 84),(R Z7457 u80 80),Z555⟩,⟨(R u93 Z1281 93),(R Z5302 u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2183,Z5992,Z2183,Z2183⟩,⟨Z3018,Z6743,Z3018,Z3018⟩⟩,⟨⟨Z714,(R Z4667 u126 126),Z7625,Z714⟩,⟨Z1411,Z5439,Z1411,Z1411⟩,⟨(R u109 Z2324 109),Z6182,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3351,Z6869,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3392,Z6885,(R u1 Z5 1)⟩,⟨(R Z721 u80 80),(R Z4690 u127 127),Z7638,(R Z721 u80 80)⟩,⟨Z1416,(R Z5453 u127 127),Z1416,Z1416⟩,⟨(R u45 Z2331 45),Z6200,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z165 u36 36),Z3633,(R Z7069 u80 80),(R Z165 u36 36)⟩,⟨Z988,Z5036,Z988,Z988⟩,⟨Z1553,Z5601,Z1553,Z1553⟩,⟨(R u113 Z2555 113),Z6378,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z406,Z3882,(R Z7303 u80 80),Z406⟩,⟨Z1148,(R Z5181 u126 126),Z1148,Z1148⟩,⟨(R u100 Z1860 100),Z5798,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2809,Z6578,Z2809,Z2809⟩⟩,⟨⟨Z560,(R Z4288 u84 84),(R Z7470 u80 80),Z560⟩,⟨Z1304,(R (R Z5312 u126 126) u127 127),Z1304,Z1304⟩,⟨Z2188,Z6006,Z2188,Z2188⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6749 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3454,Z6930,(R u65 Z34 65)⟩,⟨Z778,(R (R Z4731 u126 126) u127 127),Z7685,Z778⟩,⟨(R u60 Z1432 60),(R Z5492 u126 126),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2383 45),Z6254,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u8 Z261 8),Z3682,Z7101,(R u8 Z261 8)⟩,⟨Z1005,(R Z5071 u126 126),Z1005,Z1005⟩,⟨Z1606,(R Z5649 u127 127),Z1606,Z1606⟩,⟨(R u113 Z2604 113),Z6426,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z482,(R Z4118 u127 127),Z7364,Z482⟩,⟨Z1179,(R (R Z5206 u84 84) u126 126),Z1179,Z1179⟩,⟨(R Z1945 u40 40),(R (R Z5833 u103 103) u126 126),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u64 Z2851 64),Z6654,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z576,(R Z4362 u126 126),Z7498,Z576⟩,⟨Z1342,(R Z5341 u84 84),Z1342,Z1342⟩,⟨Z2238,(R Z6044 u80 80),Z2238,Z2238⟩,⟨(R u64 (R u60 Z3069 60) 64),(R Z6780 u80 80),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3505,Z6956,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4940 u84 84),Z7738,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1484 93),(R Z5530 u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u104 Z2466 104),(R Z6301 u80 80),(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨Z300,Z3758,Z7156,Z300⟩,⟨Z1091,(R Z5101 u127 127),Z1091,Z1091⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5688,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2708 113),Z6472,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z506,Z4170,(R Z7409 u80 80),Z506⟩,⟨Z1201,(R Z5246 u127 127),Z1201,Z1201⟩,⟨(R Z2001 u40 40),(R Z5864 u126 126),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2902 49),Z6690,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z595,Z4454,Z7532,Z595⟩,⟨Z1362,(R (R Z5382 u84 84) u103 103),Z1362,Z1362⟩,⟨Z2269,Z6094,Z2269,Z2269⟩,⟨(R u64 Z3268 64),Z6801,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3566,Z7016,(R u1 Z103 1)⟩,⟨(R Z932 u84 84),(R Z4977 u126 126),Z7835,(R Z932 u84 84)⟩,⟨Z1500,Z5567,Z1500,Z1500⟩,⟨(R u113 Z2521 113),(R Z6338 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3816,(R Z7199 u80 80),(R u8 Z354 8)⟩,⟨Z1127,Z5144,Z1127,Z1127⟩,⟨(R Z1789 u36 36),(R (R Z5730 u103 103) u126 126),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2776,Z6520,Z2776,Z2776⟩⟩,⟨⟨Z541,Z4239,(R Z7434 u80 80),Z541⟩,⟨Z1236,(R Z5286 u103 103),Z1236,Z1236⟩,⟨Z2136,(R Z5970 u80 80),Z2136,Z2136⟩,⟨(R (R Z2993 u124 124) u126 126),Z6727,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4607,Z7575,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1393,(R (R Z5407 u84 84) u127 127),Z1393,Z1393⟩,⟨(R u109 Z2313 109),Z6146,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3317,Z6832,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3399,Z6890,(R u65 Z20 65)⟩,⟨Z741,(R Z4703 u126 126),Z7658,Z741⟩,⟨(R u60 Z1420 60),(R Z5462 u126 126),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2335 45),Z6214,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z194,Z3641,(R Z7076 u80 80),Z194⟩,⟨Z993,(R Z5049 u126 126),Z993,Z993⟩,⟨(R u29 Z1564 29),Z5620,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2574,Z6390,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z440 65),Z3886,Z7311,(R u65 Z440 65)⟩,⟨Z1155,(R Z5188 u126 126),Z1155,Z1155⟩,⟨(R u100 Z1864 100),(R Z5806 u127 127),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z2835 u127 127),Z6586,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z564,(R (R Z4308 u84 84) u126 126),(R Z7475 u80 80),Z564⟩,⟨Z1318,(R Z5321 u84 84),Z1318,Z1318⟩,⟨Z2199,Z6014,Z2199,Z2199⟩,⟨(R u60 Z3056 60),Z6757,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3460,(R Z6935 u80 80),(R u1 Z38 1)⟩,⟨Z784,Z4907,Z7712,Z784⟩,⟨Z1445,(R Z5498 u127 127),Z1445,Z1445⟩,⟨(R u45 Z2393 45),Z6270,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z281,Z3710,Z7114,Z281⟩,⟨Z1009,(R Z5076 u84 84),Z1009,Z1009⟩,⟨Z1627,Z5658,Z1627,Z1627⟩,⟨(R u113 Z2614 113),Z6438,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z489,(R Z4126 u84 84),Z7385,Z489⟩,⟨Z1183,Z5218,Z1183,Z1183⟩,⟨Z1956,(R Z5841 u126 126),Z1956,Z1956⟩,⟨Z2867,Z6662,Z2867,Z2867⟩⟩,⟨⟨Z580,(R Z4390 u103 103),Z7503,Z580⟩,⟨Z1347,(R Z5352 u84 84),Z1347,Z1347⟩,⟨Z2242,Z6054,Z2242,Z2242⟩,⟨Z3105,(R Z6786 u80 80),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3527,Z6971,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4947 u84 84),Z7782,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1488 93),Z5538,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2506 113),(R Z6306 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3763,Z7167,(R u8 Z309 8)⟩,⟨Z1107,Z5111,Z1107,Z1107⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5696 u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2734,Z6480,Z2734,Z2734⟩⟩,⟨⟨Z510,(R Z4186 u127 127),(R Z7417 u80 80),Z510⟩,⟨(R u8 Z1207 8),(R Z5256 u126 126),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5883,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u113 Z2934 113),Z6701,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z606,(R Z4510 u127 127),Z7547,Z606⟩,⟨Z1370,(R (R Z5392 u84 84) u103 103),Z1370,Z1370⟩,⟨Z2275,(R Z6110 u80 80),Z2275,Z2275⟩,⟨(R u64 Z3272 64),Z6807,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3577,Z7022,(R u65 Z117 65)⟩,⟨Z941,Z4991,Z7846,Z941⟩,⟨(R u29 Z1505 29),Z5573,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2525 49),(R Z6343 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3830,Z7239,(R u8 Z359 8)⟩,⟨Z1134,Z5159,Z1134,Z1134⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5736 u126 126),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R Z2784 u126 126),Z6536,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z545,(R Z4251 u127 127),(R Z7441 u80 80),Z545⟩,⟨(R Z1251 u72 72),(R (R Z5291 u103 103) u127 127),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2151,Z5978,Z2151,Z2151⟩,⟨(R Z2997 u126 126),Z6734,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z671,(R Z4630 u103 103),Z7582,Z671⟩,⟨Z1400,(R (R Z5414 u84 84) u127 127),Z1400,Z1400⟩,⟨(R u109 Z2317 109),Z6156,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3323,Z6836,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,Z6896,(R u65 Z24 65)⟩,⟨Z748,(R Z4708 u127 127),Z7671,Z748⟩,⟨Z1424,Z5475,Z1424,Z1424⟩,⟨(R u45 Z2339 45),Z6226,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3649,Z7082,(R u65 Z226 65)⟩,⟨Z997,(R (R Z5056 u126 126) u127 127),Z997,Z997⟩,⟨(R u29 Z1568 29),Z5632,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2579 49),Z6406,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z455,(R Z4060 u84 84),Z7330,Z455⟩,⟨Z1167,(R Z5194 u84 84),Z1167,Z1167⟩,⟨(R u109 Z1906 109),(R Z5813 u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6630,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z568,Z4314,(R Z7484 u80 80),Z568⟩,⟨Z1328,(R (R Z5326 u84 84) u127 127),Z1328,Z1328⟩,⟨Z2212,Z6022,Z2212,Z2212⟩,⟨(R u60 Z3060 60),Z6766,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3465,(R Z6943 u80 80),(R u1 Z42 1)⟩,⟨Z790,Z4917,Z7716,Z790⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5508 u126 126) u127 127),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2397 45),Z6282,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z292,Z3729,Z7122,Z292⟩,⟨(R u29 Z1044 29),(R Z5083 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1654 u128 128),Z5673,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2628,Z6452,Z2628,Z2628⟩⟩,⟨⟨Z497,Z4138,(R Z7398 u80 80),Z497⟩,⟨Z1192,Z5229,Z1192,Z1192⟩,⟨Z1969,(R Z5848 u126 126),Z1969,Z1969⟩,⟨(R u104 Z2876 104),Z6674,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨Z584,Z4406,Z7508,Z584⟩,⟨Z1353,(R (R Z5362 u84 84) u127 127),Z1353,Z1353⟩,⟨(R u60 Z2248 60),Z6068,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6790 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3533,Z6979,(R u1 Z89 1)⟩,⟨Z906,Z4959,Z7794,Z906⟩,⟨(R u93 Z1492 93),Z5554,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2510 113),(R Z6314 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z340,Z3769,Z7177,Z340⟩,⟨Z1116,Z5120,Z1116,Z1116⟩,⟨(R Z1735 u36 36),(R Z5703 u126 126),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2751,Z6496,Z2751,Z2751⟩⟩,⟨⟨Z519,Z4194,(R Z7424 u80 80),Z519⟩,⟨(R u8 Z1215 8),(R Z5266 u126 126),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u45 Z2089 45),Z5942,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u60 Z2949 60),(R Z6716 u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z613 u80 80),Z4537,Z7554,(R Z613 u80 80)⟩,⟨Z1381,(R Z5397 u84 84),Z1381,Z1381⟩,⟨(R u100 Z2283 100),Z6118,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u64 (R u60 Z3276 60) 64),Z6813,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3594,Z7029,(R u65 Z127 65)⟩,⟨Z960,Z5007,Z960,Z960⟩,⟨(R u29 Z1509 29),(R Z5580 u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2529 49),Z6352,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z367 8),Z3868,Z7275,(R u8 Z367 8)⟩,⟨Z1139,(R Z5164 u127 127),Z1139,Z1139⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5745 u126 126),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2795,Z6550,Z2795,Z2795⟩⟩,⟨⟨Z550,(R Z4260 u84 84),(R Z7451 u80 80),Z550⟩,⟨(R u29 Z1255 29),(R Z5296 u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2159,Z5986,Z2159,Z2159⟩,⟨(R u60 Z3005 60),Z6739,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z694,(R (R Z4647 u103 103) u127 127),Z7612,Z694⟩,⟨Z1408,Z5427,Z1408,Z1408⟩,⟨(R u109 Z2321 109),Z6170,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3335,Z6865,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3434,Z6905,(R u65 Z28 65)⟩,⟨(R Z772 u80 80),(R Z4718 u127 127),Z7678,(R Z772 u80 80)⟩,⟨(R u60 Z1428 60),(R Z5483 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2360 109),Z6242,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3675,Z7092,(R u65 Z239 65)⟩,⟨Z1001,Z5062,Z1001,Z1001⟩,⟨(R u93 Z1582 93),(R Z5641 u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2590 49),Z6414,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z472,Z4074,Z7341,Z472⟩,⟨Z1173,(R (R Z5200 u84 84) u103 103),Z1173,Z1173⟩,⟨Z1931,(R (R Z5826 u103 103) u126 126),Z1931,Z1931⟩,⟨Z2844,Z6638,Z2844,Z2844⟩⟩,⟨⟨Z572,(R Z4338 u103 103),Z7491,Z572⟩,⟨Z1335,(R Z5336 u84 84),Z1335,Z1335⟩,⟨Z2231,Z6036,Z2231,Z2231⟩,⟨(R u64 (R u60 Z3064 60) 64),Z6775,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3495,Z6952,(R u65 Z62 65)⟩,⟨(R u8 Z795 8),Z4931,Z7725,(R u8 Z795 8)⟩,⟨(R u29 Z1470 29),Z5523,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2421 109),(R Z6294 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3738,Z7143,(R Z296 u72 72)⟩,⟨(R u93 Z1076 93),Z5096,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5681 u103 103),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u100 Z2660 100),Z6460,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z501,Z4154,(R Z7405 u80 80),Z501⟩,⟨Z1197,(R Z5234 u127 127),Z1197,Z1197⟩,⟨Z1996,(R Z5856 u127 127),Z1996,Z1996⟩,⟨(R u104 Z2885 104),Z6681,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨Z590,Z4426,Z7515,Z590⟩,⟨Z1357,(R Z5368 u84 84),Z1357,Z1357⟩,⟨Z2255,Z6080,Z2255,Z2255⟩,⟨Z3237,Z6795,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3543,Z6989,(R u1 Z99 1)⟩,⟨Z927,Z4968,Z7825,Z927⟩,⟨(R u93 Z1496 93),(R Z5561 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2514 113),(R Z6326 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3794,(R Z7191 u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨Z1121,Z5133,Z1121,Z1121⟩,⟨Z1763,(R Z5724 u127 127),Z1763,Z1763⟩,⟨Z2757,Z6510,Z2757,Z2757⟩⟩,⟨⟨Z534,Z4212,(R Z7429 u80 80),Z534⟩,⟨(R u8 Z1221 8),Z5281,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u109 Z2115 109),Z5962,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2959 60),Z6722,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z618,(R Z4550 u127 127),Z7567,Z618⟩,⟨Z1388,(R (R Z5402 u84 84) u127 127),Z1388,Z1388⟩,⟨(R u45 Z2299 45),Z6130,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3280 64),Z6824,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨Z139,Z3614,Z7059,Z139⟩,⟨(R Z983 u84 84),(R Z5028 u127 127),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1529 93),Z5587,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2550 113),Z6362,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z3877,(R Z7296 u80 80),(R (R u8 Z376 8) u40 40)⟩,⟨Z1144,Z5174,Z1144,Z1144⟩,⟨(R u100 Z1854 100),(R (R Z5752 u126 126) u127 127),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2803,Z6560,Z2803,Z2803⟩⟩,⟨⟨Z556,(R Z4272 u84 84),(R Z7458 u80 80),Z556⟩,⟨(R u93 Z1286 93),(R Z5305 u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2184,Z5994,Z2184,Z2184⟩,⟨(R (R Z3046 u124 124) u127 127),Z6744,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z715,(R Z4668 u126 126),Z7628,Z715⟩,⟨Z1412,(R Z5441 u126 126),Z1412,Z1412⟩,⟨(R u109 Z2325 109),Z6184,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3352,Z6871,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3393,(R Z6886 u80 80),(R u1 Z15 1)⟩,⟨Z722,(R Z4691 u127 127),Z7640,Z722⟩,⟨(R u60 Z1417 60),Z5457,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2332 45),Z6208,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u100 Z176 100),Z3635,(R Z7070 u80 80),(R u100 Z176 100)⟩,⟨Z990,(R Z5041 u127 127),Z990,Z990⟩,⟨(R u29 Z1554 29),Z5603,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2556 113),Z6380,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3883,(R Z7304 u80 80),(R u1 Z408 1)⟩,⟨Z1149,(R Z5182 u127 127),Z1149,Z1149⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5800 u126 126),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨Z2817,Z6580,Z2817,Z2817⟩⟩,⟨⟨Z561,(R Z4294 u84 84),(R Z7471 u80 80),Z561⟩,⟨Z1307,(R Z5313 u84 84),Z1307,Z1307⟩,⟨Z2189,Z6008,Z2189,Z2189⟩,⟨(R u64 (R u60 Z3053 60) 64),Z6750,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3455,(R Z6932 u80 80),Z35⟩,⟨(R u8 Z779 8),(R (R Z4732 u126 126) u127 127),Z7688,(R u8 Z779 8)⟩,⟨(R u60 Z1433 60),Z5494,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2384 45),Z6258,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u8 Z262 8),Z3684,Z7107,(R u8 Z262 8)⟩,⟨Z1006,(R Z5072 u127 127),Z1006,Z1006⟩,⟨Z1623,(R (R Z5652 u126 126) u127 127),Z1623,Z1623⟩,⟨(R u113 Z2605 113),Z6428,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z483,(R Z4119 u127 127),Z7377,Z483⟩,⟨Z1180,(R (R Z5207 u84 84) u127 127),Z1180,Z1180⟩,⟨(R Z1946 u40 40),(R (R Z5834 u103 103) u127 127),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2853,Z6656,Z2853,Z2853⟩⟩,⟨⟨Z577,(R Z4366 u127 127),Z7499,Z577⟩,⟨Z1343,(R Z5345 u84 84),Z1343,Z1343⟩,⟨Z2239,Z6046,Z2239,Z2239⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z6781 u80 80),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3506,Z6959,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4941 u84 84),Z7749,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1485 93),(R Z5531 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u104 Z2472 104),(R Z6302 u80 80),(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨(R u8 Z304 8),Z3759,Z7160,(R u8 Z304 8)⟩,⟨Z1095,Z5104,Z1095,Z1095⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5691 u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2713 113),Z6474,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z507,Z4175,(R Z7411 u80 80),Z507⟩,⟨Z1202,Z5252,Z1202,Z1202⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z5865 u127 127),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u113 Z2921 113),Z6692,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z599,(R Z4462 u126 126),Z7533,Z599⟩,⟨Z1365,(R Z5385 u84 84),Z1365,Z1365⟩,⟨(R u100 Z2270 100),Z6096,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u64 (R u60 Z3269 60) 64),Z6803,(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,Z7017,(R u1 Z104 1)⟩,⟨(R Z933 u84 84),(R Z4978 u127 127),Z7838,(R Z933 u84 84)⟩,⟨(R u29 Z1501 29),(R Z5570 u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2522,(R Z6340 u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u8 Z355 8),Z3817,(R Z7200 u80 80),(R u8 Z355 8)⟩,⟨Z1128,(R Z5146 u126 126),Z1128,Z1128⟩,⟨(R u100 Z1799 100),(R (R Z5731 u103 103) u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2781 u126 126),Z6524,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z542,(R Z4246 u126 126),(R Z7437 u80 80),Z542⟩,⟨Z1242,(R Z5287 u103 103),Z1242,Z1242⟩,⟨Z2144,(R Z5972 u80 80),Z2144,Z2144⟩,⟨(R (R Z2994 u124 124) u126 126),Z6728,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4608,Z7576,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1394,(R (R Z5410 u84 84) u126 126),Z1394,Z1394⟩,⟨(R u109 Z2314 109),Z6148,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3318,Z6833,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3410,Z6892,(R u65 Z21 65)⟩,⟨Z745,(R Z4704 u126 126),Z7667,Z745⟩,⟨Z1421,(R Z5463 u127 127),Z1421,Z1421⟩,⟨(R u45 Z2336 45),Z6216,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3642,(R Z7077 u80 80),(R u1 Z195 1)⟩,⟨Z994,(R Z5050 u127 127),Z994,Z994⟩,⟨(R u29 Z1565 29),Z5621,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2575,Z6394,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z446 65),Z4050,Z7313,(R u65 Z446 65)⟩,⟨Z1158,(R Z5189 u127 127),Z1158,Z1158⟩,⟨(R u100 Z1868 100),(R Z5809 u126 126),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R Z2836 u103 103),Z6588,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z565,(R (R Z4309 u84 84) u127 127),(R Z7476 u80 80),Z565⟩,⟨Z1321,(R Z5322 u84 84),Z1321,Z1321⟩,⟨Z2205,Z6016,Z2205,Z2205⟩,⟨(R u64 (R u60 Z3057 60) 64),Z6758,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3462,(R Z6939 u80 80),(R u1 Z39 1)⟩,⟨(R u8 Z785 8),Z4910,Z7713,(R u8 Z785 8)⟩,⟨Z1451,(R Z5501 u126 126),Z1451,Z1451⟩,⟨(R u45 Z2394 45),Z6272,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z282,Z3715,Z7115,Z282⟩,⟨Z1010,(R Z5077 u84 84),Z1010,Z1010⟩,⟨Z1637,Z5659,Z1637,Z1637⟩,⟨(R u113 Z2615 113),Z6440,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z491,(R Z4128 u84 84),Z7386,Z491⟩,⟨Z1184,(R Z5220 u126 126),Z1184,Z1184⟩,⟨(R u104 Z1963 104),(R Z5842 u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u104 Z2869 104),Z6664,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z581,(R Z4392 u103 103),Z7505,Z581⟩,⟨Z1348,(R Z5357 u84 84),Z1348,Z1348⟩,⟨Z2243,Z6058,Z2243,Z2243⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6787 u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3528,Z6975,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4948 u84 84),Z7784,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1489 93),(R Z5540 u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2507 113),(R Z6307 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3764,Z7168,(R u8 Z310 8)⟩,⟨Z1108,(R Z5114 u127 127),Z1108,Z1108⟩,⟨Z1712,(R Z5697 u127 127),Z1712,Z1712⟩,⟨Z2748,Z6484,Z2748,Z2748⟩⟩,⟨⟨Z511,(R Z4187 u127 127),(R Z7420 u80 80),Z511⟩,⟨(R u8 Z1209 8),(R Z5257 u127 127),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u104 (R (R Z2080 u72 72) u103 103) 104),Z5902,(R u104 (R (R Z2080 u72 72) u103 103) 104),(R u104 (R (R Z2080 u72 72) u103 103) 104)⟩,⟨(R u113 Z2939 113),Z6704,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z607,Z4519,Z7549,Z607⟩,⟨Z1374,(R (R Z5393 u84 84) u103 103),Z1374,Z1374⟩,⟨(R u100 Z2277 100),(R Z6112 u80 80),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u64 Z3273 64),Z6808,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,Z7024,(R u65 Z118 65)⟩,⟨Z945,Z4997,Z945,Z945⟩,⟨(R u29 Z1506 29),(R Z5575 u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2526 49),(R Z6344 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z361 8),Z3854,Z7241,(R u8 Z361 8)⟩,⟨Z1135,Z5160,Z1135,Z1135⟩,⟨(R u100 Z1846 100),(R Z5737 u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2785 u126 126),Z6544,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z546,(R Z4254 u84 84),(R Z7442 u80 80),Z546⟩,⟨(R (R Z1252 u72 72) u84 84),Z5292,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2152,Z5980,Z2152,Z2152⟩,⟨(R (R Z2998 u124 124) u126 126),Z6735,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z682,(R Z4635 u103 103),Z7583,Z682⟩,⟨Z1402,(R (R (R Z5417 u84 84) u126 126) u127 127),Z1402,Z1402⟩,⟨(R u109 Z2318 109),Z6158,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3327,Z6849,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3422,Z6897,(R u65 Z25 65)⟩,⟨Z750,(R Z4714 u126 126),Z7673,Z750⟩,⟨Z1425,Z5476,Z1425,Z1425⟩,⟨(R u109 Z2356 109),Z6228,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3651,Z7083,(R u65 Z227 65)⟩,⟨Z998,(R Z5057 u84 84),Z998,Z998⟩,⟨(R u29 Z1569 29),Z5633,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2587 49),Z6408,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z459,Z4062,Z7332,Z459⟩,⟨Z1169,(R Z5195 u84 84),Z1169,Z1169⟩,⟨(R Z1920 u103 103),(R (R Z5816 u126 126) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2840,Z6632,Z2840,Z2840⟩⟩,⟨⟨Z569,Z4318,(R Z7486 u80 80),Z569⟩,⟨Z1329,(R Z5329 u84 84),Z1329,Z1329⟩,⟨Z2223,Z6024,Z2223,Z2223⟩,⟨(R u60 Z3061 60),Z6767,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3467,(R Z6944 u80 80),(R u1 Z43 1)⟩,⟨(R u8 Z791 8),(R Z4921 u84 84),Z7720,(R u8 Z791 8)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5516,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2398 45),Z6284,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z293,Z3733,Z7125,Z293⟩,⟨(R u29 Z1056 29),(R Z5084 u84 84),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5674,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u60 Z2637 60),Z6454,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z498,Z4142,(R Z7399 u80 80),Z498⟩,⟨Z1193,Z5230,Z1193,Z1193⟩,⟨Z1975,(R Z5849 u127 127),Z1975,Z1975⟩,⟨(R u104 Z2878 104),Z6676,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z585,(R Z4414 u126 126),Z7509,Z585⟩,⟨Z1354,(R Z5364 u84 84),Z1354,Z1354⟩,⟨Z2249,Z6074,Z2249,Z2249⟩,⟨(R u64 Z3169 64),(R Z6791 u80 80),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3536,Z6980,(R u1 Z90 1)⟩,⟨Z907,Z4961,Z7820,Z907⟩,⟨(R u93 Z1493 93),(R Z5558 u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2511 113),(R Z6316 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z343,Z3773,Z7181,Z343⟩,⟨Z1117,Z5122,Z1117,Z1117⟩,⟨(R Z1736 u36 36),(R Z5704 u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2754,Z6500,Z2754,Z2754⟩⟩,⟨⟨Z522,Z4198,(R Z7425 u80 80),Z522⟩,⟨(R u8 Z1217 8),(R Z5267 u127 127),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u45 Z2090 45),Z5954,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u60 Z2950 60),Z6717,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z614 u80 80),Z4539,Z7555,(R Z614 u80 80)⟩,⟨Z1382,(R Z5398 u84 84),Z1382,Z1382⟩,⟨(R u100 Z2286 100),Z6120,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u64 (R u60 Z3277 60) 64),Z6815,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3595,Z7034,(R u65 Z128 65)⟩,⟨Z962,(R Z5010 u126 126),Z962,Z962⟩,⟨(R u29 Z1510 29),(R Z5582 u126 126),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2530 49),Z6354,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z370 8),Z3873,Z7280,(R u8 Z370 8)⟩,⟨Z1140,(R Z5167 u103 103),Z1140,Z1140⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5746 u127 127),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2796,Z6552,Z2796,Z2796⟩⟩,⟨⟨Z551,(R Z4262 u84 84),(R Z7454 u80 80),Z551⟩,⟨(R u29 Z1261 29),(R Z5297 u127 127),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2178,Z5988,Z2178,Z2178⟩,⟨(R u60 Z3006 60),Z6741,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z695,Z4649,Z7618,Z695⟩,⟨Z1409,Z5434,Z1409,Z1409⟩,⟨(R u109 Z2322 109),(R Z6174 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3337,Z6866,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3436,Z6911,(R u65 Z29 65)⟩,⟨(R Z773 u80 80),(R Z4719 u127 127),Z7679,(R Z773 u80 80)⟩,⟨(R u60 Z1429 60),(R (R Z5486 u103 103) u126 126),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2362 109),Z6246,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z244,Z3677,Z7093,Z244⟩,⟨Z1002,Z5064,Z1002,Z1002⟩,⟨(R u93 Z1590 93),(R Z5645 u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2591 49),Z6416,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z475,Z4086,Z7346,Z475⟩,⟨Z1175,(R Z5202 u84 84),Z1175,Z1175⟩,⟨Z1941,(R (R Z5827 u103 103) u127 127),Z1941,Z1941⟩,⟨(R u64 Z2845 64),Z6640,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z573,Z4345,Z7494,Z573⟩,⟨Z1336,(R (R Z5338 u84 84) u126 126),Z1336,Z1336⟩,⟨Z2235,Z6038,Z2235,Z2235⟩,⟨(R u60 Z3066 60),Z6776,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3496,Z6953,(R u65 Z63 65)⟩,⟨(R u8 Z797 8),Z4932,Z7728,(R u8 Z797 8)⟩,⟨(R u29 Z1474 29),(R Z5524 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2435,(R Z6296 u80 80),Z2435,Z2435⟩⟩,⟨⟨(R Z297 u72 72),Z3739,Z7152,(R Z297 u72 72)⟩,⟨(R u93 Z1077 93),Z5097,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5682 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6466,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z503,Z4155,(R Z7406 u80 80),Z503⟩,⟨Z1198,Z5240,Z1198,Z1198⟩,⟨(R Z1998 u40 40),(R Z5858 u126 126),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2888 u128 128),Z6682,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z591,Z4434,Z7516,Z591⟩,⟨Z1358,(R Z5369 u84 84),Z1358,Z1358⟩,⟨(R u60 Z2258 60),Z6082,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u64 (R u60 Z3265 60) 64),Z6796,(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3547,Z6996,(R u1 Z100 1)⟩,⟨Z928,(R Z4971 u103 103),Z7828,Z928⟩,⟨(R u93 Z1497 93),(R Z5562 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2515 113),(R Z6328 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3795,(R Z7192 u80 80),(R (R Z350 u72 72) u103 103)⟩,⟨Z1122,(R Z5137 u127 127),Z1122,Z1122⟩,⟨Z1765,(R Z5725 u103 103),Z1765,Z1765⟩,⟨Z2759,Z6512,Z2759,Z2759⟩⟩,⟨⟨Z536,Z4219,(R Z7430 u80 80),Z536⟩,⟨Z1223,(R Z5283 u126 126),Z1223,Z1223⟩,⟨(R u109 Z2122 109),Z5964,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2961 60),Z6724,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4551 u127 127),Z7571,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1389,(R Z5403 u84 84),Z1389,Z1389⟩,⟨(R u45 Z2303 45),Z6134,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 (R u60 Z3281 60) 64),Z6825,(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩⟩,⟨⟨⟨Z141,Z3615,Z7061,Z141⟩,⟨(R Z984 u84 84),(R Z5030 u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1531 93),Z5593,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2552 113),Z6366,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R u8 Z377 8) u40 40),Z3878,(R Z7298 u80 80),(R (R u8 Z377 8) u40 40)⟩,⟨Z1145,(R Z5176 u126 126),Z1145,Z1145⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5791 u103 103),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2805,Z6562,Z2805,Z2805⟩⟩,⟨⟨Z557,(R Z4278 u84 84),(R Z7459 u80 80),Z557⟩,⟨(R u93 Z1287 93),(R Z5306 u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2185,Z5996,Z2185,Z2185⟩,⟨(R (R Z3047 u124 124) u127 127),Z6745,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z718 u80 80),Z4677,Z7630,(R Z718 u80 80)⟩,⟨Z1413,Z5448,Z1413,Z1413⟩,⟨(R u109 Z2326 109),Z6186,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3357,Z6876,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3395,Z6887,(R u1 Z18 1)⟩,⟨Z724,(R Z4701 u126 126),Z7641,Z724⟩,⟨Z1418,Z5459,Z1418,Z1418⟩,⟨(R u45 Z2333 45),Z6210,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u100 Z182 100),Z3637,(R Z7071 u80 80),(R u100 Z182 100)⟩,⟨Z991,Z5042,Z991,Z991⟩,⟨(R u29 Z1555 29),(R Z5606 u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2557 113),Z6382,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z429,Z3884,(R Z7305 u80 80),Z429⟩,⟨Z1151,(R Z5185 u126 126),Z1151,Z1151⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5801 u127 127),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2820,Z6582,Z2820,Z2820⟩⟩,⟨⟨Z562,(R Z4300 u84 84),(R Z7472 u80 80),Z562⟩,⟨Z1309,(R Z5316 u84 84),Z1309,Z1309⟩,⟨Z2197,Z6010,Z2197,Z2197⟩,⟨(R u60 Z3054 60),Z6751,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3456,(R Z6933 u80 80),(R u1 Z36 1)⟩,⟨Z781,Z4904,Z7698,Z781⟩,⟨Z1440,Z5495,Z1440,Z1440⟩,⟨(R u45 Z2385 45),Z6266,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u8 Z263 8),Z3688,Z7111,(R u8 Z263 8)⟩,⟨Z1007,(R Z5073 u84 84),Z1007,Z1007⟩,⟨(R u64 Z1624 64),Z5656,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2612 113),Z6430,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z485,Z4122,Z7379,Z485⟩,⟨Z1181,Z5213,Z1181,Z1181⟩,⟨(R Z1948 u40 40),(R (R (R Z5837 u103 103) u126 126) u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u64 Z2855 64),Z6658,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z578,Z4370,Z7501,Z578⟩,⟨Z1344,(R Z5347 u84 84),Z1344,Z1344⟩,⟨Z2240,Z6050,Z2240,Z2240⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z6782 u80 80),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3509,Z6965,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4945 u84 84),Z7761,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1486 93),Z5535,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6303 u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R u8 Z307 8),Z3761,Z7161,(R u8 Z307 8)⟩,⟨Z1096,(R Z5107 u103 103),Z1096,Z1096⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5693,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2714 113),Z6476,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z508,(R Z4182 u126 126),(R Z7412 u80 80),Z508⟩,⟨Z1203,Z5253,Z1203,Z1203⟩,⟨(R u104 (R u100 Z2068 100) 104),(R (R Z5868 u126 126) u127 127),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R u113 Z2928 113),Z6694,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z601,(R Z4466 u127 127),Z7537,Z601⟩,⟨Z1368,(R (R Z5388 u84 84) u126 126),Z1368,Z1368⟩,⟨Z2272,Z6102,Z2272,Z2272⟩,⟨(R u64 (R u60 Z3270 60) 64),Z6804,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3574,Z7019,(R u65 Z115 65)⟩,⟨Z934,Z4979,Z7840,Z934⟩,⟨(R u29 Z1502 29),(R Z5571 u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2523 49),(R Z6341 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3818,Z7202,(R u8 Z356 8)⟩,⟨Z1132,(R Z5157 u103 103),Z1132,Z1132⟩,⟨(R u100 Z1800 100),Z5733,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2782 u126 126),Z6528,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z543,(R Z4247 u126 126),(R Z7438 u80 80),Z543⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5288 u103 103),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2145,Z5974,Z2145,Z2145⟩,⟨(R (R Z2995 u124 124) u126 126),Z6729,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4615 u126 126),Z7578,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1395,(R (R Z5411 u84 84) u127 127),Z1395,Z1395⟩,⟨(R u109 Z2315 109),Z6150,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3319,Z6834,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,Z6894,(R u65 Z22 65)⟩,⟨Z746,(R Z4706 u127 127),Z7668,Z746⟩,⟨(R u60 Z1422 60),(R Z5473 u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2337 45),Z6220,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z218,Z3644,(R Z7079 u80 80),Z218⟩,⟨Z995,(R Z5052 u126 126),Z995,Z995⟩,⟨(R u29 Z1566 29),(R Z5623 u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2576 49),Z6402,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4054,Z7318,(R u65 Z447 65)⟩,⟨Z1161,(R (R Z5192 u126 126) u127 127),Z1161,Z1161⟩,⟨(R u45 Z1873 45),(R Z5810 u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6592,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z566,(R (R Z4310 u84 84) u127 127),(R Z7477 u80 80),Z566⟩,⟨Z1323,(R Z5323 u84 84),Z1323,Z1323⟩,⟨Z2207,Z6018,Z2207,Z2207⟩,⟨(R u64 (R u60 Z3058 60) 64),Z6761,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3463,(R Z6940 u80 80),(R u1 Z40 1)⟩,⟨(R u8 Z786 8),Z4914,Z7714,(R u8 Z786 8)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5502 u127 127),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2395 45),Z6274,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z290,Z3719,Z7116,Z290⟩,⟨Z1011,(R Z5079 u84 84),Z1011,Z1011⟩,⟨Z1643,(R Z5661 u126 126),Z1643,Z1643⟩,⟨(R u113 Z2616 113),Z6442,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z492,Z4130,Z7390,Z492⟩,⟨Z1186,(R Z5221 u127 127),Z1186,Z1186⟩,⟨(R u104 Z1966 104),(R Z5845 u126 126),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u104 Z2872 104),Z6666,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z582,Z4396,Z7506,Z582⟩,⟨Z1349,(R Z5358 u84 84),Z1349,Z1349⟩,⟨(R u60 Z2245 60),Z6060,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6788 u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨Z87,Z3530,Z6976,Z87⟩,⟨Z883,(R (R Z4950 u84 84) u126 126),Z7785,Z883⟩,⟨(R u93 Z1490 93),(R Z5541 u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2508 113),(R Z6308 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z316,Z3765,Z7170,Z316⟩,⟨Z1111,Z5116,Z1111,Z1111⟩,⟨Z1729,(R Z5700 u126 126),Z1729,Z1729⟩,⟨Z2749,Z6486,Z2749,Z2749⟩⟩,⟨⟨Z512,(R Z4190 u84 84),(R Z7421 u80 80),Z512⟩,⟨(R u8 Z1211 8),Z5263,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2083,Z5907,Z2083,Z2083⟩,⟨Z2946,Z6713,Z2946,Z2946⟩⟩,⟨⟨Z611,(R Z4523 u103 103),Z7550,Z611⟩,⟨Z1377,(R (R (R Z5395 u84 84) u103 103) u126 126),Z1377,Z1377⟩,⟨(R u100 Z2279 100),Z6114,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u64 Z3274 64),Z6811,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3591,Z7027,(R u65 Z125 65)⟩,⟨Z957,(R Z5001 u127 127),Z957,Z957⟩,⟨(R u29 Z1507 29),(R Z5576 u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2527 49),Z6349,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u8 Z364 8),Z3861,Z7259,(R u8 Z364 8)⟩,⟨Z1137,Z5161,Z1137,Z1137⟩,⟨(R u100 Z1847 100),(R Z5741 u126 126),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2786 u126 126),Z6546,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z547,(R Z4256 u84 84),(R Z7448 u80 80),Z547⟩,⟨(R (R Z1253 u72 72) u84 84),Z5293,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2154,Z5982,Z2154,Z2154⟩,⟨Z2999,Z6736,Z2999,Z2999⟩⟩,⟨⟨Z692,(R (R Z4642 u103 103) u126 126),Z7585,Z692⟩,⟨Z1406,Z5420,Z1406,Z1406⟩,⟨(R u109 Z2319 109),Z6160,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3328,Z6863,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3427,Z6899,(R u65 Z26 65)⟩,⟨Z768,(R Z4715 u126 126),Z7674,Z768⟩,⟨(R u60 Z1426 60),(R Z5479 u126 126),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2357 109),(R Z6234 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3671,Z7084,(R u65 Z232 65)⟩,⟨Z999,Z5058,Z999,Z999⟩,⟨(R u93 Z1580 93),(R Z5636 u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2588 49),Z6410,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z465,Z4066,Z7334,Z465⟩,⟨Z1170,(R Z5197 u84 84),Z1170,Z1170⟩,⟨Z1924,(R (R Z5821 u103 103) u126 126),Z1924,Z1924⟩,⟨Z2841,Z6634,Z2841,Z2841⟩⟩,⟨⟨Z570,Z4322,Z7489,Z570⟩,⟨Z1330,(R (R Z5332 u84 84) u103 103),Z1330,Z1330⟩,⟨Z2225,Z6030,Z2225,Z2225⟩,⟨(R u60 Z3062 60),Z6768,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3488,Z6946,(R u1 Z44 1)⟩,⟨(R u8 Z792 8),Z4926,Z7721,(R u8 Z792 8)⟩,⟨(R u29 Z1468 29),(R Z5519 u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2409 109),Z6286,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3735,Z7126,(R Z294 u72 72)⟩,⟨(R u29 Z1057 29),(R (R Z5087 u84 84) u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5675,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u60 Z2646 60),Z6456,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z499,Z4146,(R Z7400 u80 80),Z499⟩,⟨Z1195,Z5231,Z1195,Z1195⟩,⟨Z1989,(R (R Z5852 u126 126) u127 127),Z1989,Z1989⟩,⟨Z2879,Z6678,Z2879,Z2879⟩⟩,⟨⟨Z586,(R Z4418 u127 127),Z7510,Z586⟩,⟨Z1355,(R (R Z5365 u84 84) u103 103),Z1355,Z1355⟩,⟨(R u60 Z2252 60),Z6076,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3183,Z6793,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3540,Z6985,(R u1 Z91 1)⟩,⟨Z908,(R Z4964 u126 126),Z7821,Z908⟩,⟨(R u93 Z1494 93),(R Z5559 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2512 113),(R Z6322 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3774,(R Z7188 u80 80),(R Z347 u72 72)⟩,⟨Z1118,(R Z5125 u126 126),Z1118,Z1118⟩,⟨(R u100 Z1749 100),(R (R Z5707 u126 126) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2755,Z6506,Z2755,Z2755⟩⟩,⟨⟨Z528,Z4202,(R Z7427 u80 80),Z528⟩,⟨(R u8 Z1218 8),(R Z5277 u103 103),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u45 Z2096 45),Z5956,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2953,Z6718,Z2953,Z2953⟩⟩,⟨⟨(R Z616 u80 80),(R Z4546 u126 126),Z7559,(R Z616 u80 80)⟩,⟨Z1383,(R Z5399 u84 84),Z1383,Z1383⟩,⟨(R Z2291 u124 124),Z6122,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u64 Z3278 64),Z6822,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3596,(R Z7053 u80 80),(R u65 Z129 65)⟩,⟨Z979,(R Z5011 u127 127),Z979,Z979⟩,⟨(R u93 Z1527 93),(R Z5583 u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2532 49),Z6356,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z374 8),Z3875,Z7285,(R u8 Z374 8)⟩,⟨Z1142,(R Z5168 u103 103),Z1142,Z1142⟩,⟨(R u100 Z1852 100),(R Z5748 u126 126),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2797,Z6556,Z2797,Z2797⟩⟩,⟨⟨Z554,(R Z4266 u84 84),(R Z7455 u80 80),Z554⟩,⟨(R u29 Z1267 29),(R Z5301 u126 126),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2182,Z5990,Z2182,Z2182⟩,⟨(R u60 Z3009 60),Z6742,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z696,(R Z4666 u126 126),Z7620,Z696⟩,⟨Z1410,Z5438,Z1410,Z1410⟩,⟨(R u109 Z2323 109),Z6178,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3339,Z6867,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3451,Z6912,(R u65 Z30 65)⟩,⟨(R Z774 u80 80),(R Z4720 u127 127),Z7680,(R Z774 u80 80)⟩,⟨Z1430,Z5489,Z1430,Z1430⟩,⟨(R u109 Z2364 109),Z6250,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z247,Z3679,Z7095,Z247⟩,⟨Z1003,Z5068,Z1003,Z1003⟩,⟨(R u93 Z1591 93),(R Z5646 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2602 113),Z6422,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z476,(R Z4114 u126 126),Z7347,Z476⟩,⟨Z1177,(R Z5203 u84 84),Z1177,Z1177⟩,⟨Z1942,(R (R Z5830 u103 103) u126 126),Z1942,Z1942⟩,⟨Z2847,Z6644,Z2847,Z2847⟩⟩,⟨⟨Z574,Z4350,Z7495,Z574⟩,⟨Z1337,(R (R Z5339 u84 84) u127 127),Z1337,Z1337⟩,⟨Z2236,Z6040,Z2236,Z2236⟩,⟨(R u60 Z3067 60),Z6777,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,Z6954,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4933,Z7730,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1477 29),Z5526,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u64 Z2441 64),(R Z6298 u80 80),(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨Z298,Z3741,Z7154,Z298⟩,⟨(R u93 Z1082 93),Z5098,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5685 u103 103) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2682 49),Z6468,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z504,(R Z4159 u103 103),(R Z7407 u80 80),Z504⟩,⟨Z1199,Z5242,Z1199,Z1199⟩,⟨(R Z1999 u40 40),(R Z5859 u127 127),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2893,Z6683,Z2893,Z2893⟩⟩,⟨⟨Z593,Z4442,Z7517,Z593⟩,⟨Z1359,(R (R Z5371 u84 84) u126 126),Z1359,Z1359⟩,⟨(R u60 Z2261 60),Z6088,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u64 Z3266 64),Z6799,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3563,Z7003,(R u1 Z101 1)⟩,⟨(R Z930 u84 84),Z4973,Z7830,(R Z930 u84 84)⟩,⟨(R u93 Z1498 93),(R (R Z5564 u103 103) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2517 113),(R Z6330 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3799,(R Z7195 u80 80),(R (R Z351 u72 72) u103 103)⟩,⟨Z1124,Z5141,Z1124,Z1124⟩,⟨(R Z1787 u36 36),(R Z5727 u103 103),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2764,Z6514,Z2764,Z2764⟩⟩,⟨⟨Z538,(R Z4222 u103 103),(R Z7431 u80 80),Z538⟩,⟨Z1229,(R Z5284 u127 127),Z1229,Z1229⟩,⟨(R u109 Z2128 109),Z5966,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z2962 60),Z6725,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4591 u103 103),Z7572,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1390,(R Z5404 u84 84),Z1390,Z1390⟩,⟨(R u45 Z2304 45),Z6136,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 (R u60 Z3282 60) 64),Z6826,(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3620,Z7066,(R u8 Z147 8)⟩,⟨(R Z985 u84 84),(R Z5031 u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1532 93),(R Z5596 u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2553 113),Z6368,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u40 40),Z3879,(R Z7300 u80 80),(R (R u8 Z378 8) u40 40)⟩,⟨Z1146,(R Z5177 u127 127),Z1146,Z1146⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R Z5795 u103 103) u127 127),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2807,Z6564,Z2807,Z2807⟩⟩,⟨⟨Z558,(R Z4280 u84 84),(R Z7468 u80 80),Z558⟩,⟨(R u93 Z1292 93),(R Z5308 u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2186,Z6002,Z2186,Z2186⟩,⟨(R (R Z3048 u124 124) u127 127),Z6746,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4686 u126 126),Z7636,(R Z719 u80 80)⟩,⟨Z1414,Z5449,Z1414,Z1414⟩,⟨(R u109 Z2328 109),Z6192,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3359,Z6879,Z3359,Z3359⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30409 ok30409)
