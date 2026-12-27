import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s28843 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309941) (lf 57349) (lf 57349)) (node (lf 319523) (lf 7896017197248293535772) (lf 319523) (lf 319523)) (node (lf 936859236700815496) (lf 1130512367248523272) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68726792233005) (lf 9445777875628221857800) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9740205143286557491204) (lf 10939121704) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3557187603) (lf 109955994976296) (lf 3557187603) (lf 3557187603)) (node (lf 1098995421161226388) (lf 1130504671606538262) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204310421687) (lf 1153012772662198304) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 46732801155093) (lf 15033720928) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 14227767340) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369933) (lf 114360350629926) (lf 8389369933) (lf 8389369933)) (node (lf 3514795) (lf 1044949473900167206) (lf 3514795) (lf 3514795))) (node (node (lf 2214797335) (lf 9371756720948718764056) (lf 2214797335) (lf 2214797335)) (node (lf 17114325151) (lf 9371909859828724056118) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 1099005862830047336) (lf 1876069) (lf 1876069)) (lf 3359035))) (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 1026919682161262724) (lf 9298113862040845713436) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 100344827939107644646129676) (lf 1130484879725854732) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139654017663206) (lf 8707908114877520871436) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 11476770955) (lf 116561319460908) (lf 11476770955) (lf 11476770955)) (node (lf 64324987297813) (lf 12214255656) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108003719927611542) (lf 91269867290656) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2072701) (lf 129756331606048) (lf 2072701) (lf 2072701))) (node (node (lf 117110136316053) (lf 702645107438092312) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717040857240) (lf 1144014369366392878) (lf 101717040857240) (lf 101717040857240)) (node (lf 8523620447) (lf 114361558589496) (lf 8523620447) (lf 8523620447)) (node (lf 3277077) (lf 9076861034940148318264) (lf 3277077) (lf 3277077))) (node (node (lf 101715094446217) (lf 9371900836136794882072) (lf 101715094446217) (lf 101715094446217)) (node (lf 46734412161093) (lf 138551887888456) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 1108016358136594459) (lf 15906676933) (lf 15906676933)) (lf 3293511))) (node (node (node (lf 13221568645) (lf 1134990677303123992) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 918821190502809630) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449665551) (lf 114359612325902) (lf 7449665551) (lf 7449665551)) (node (lf 7852679251) (lf 1153002877057499156) (lf 7852679251) (lf 7852679251))) (node (node (lf 112710479093893) (lf 12080930868) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702322458773) (lf 1008923970718318632) (lf 134702322458773) (lf 134702322458773)) (node (lf 1549291054145536024) (lf 140747891277856) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 115457101795695841518534718) (lf 936839992964333604) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 47832447049751) (lf 7895918115857467949080) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564843) (lf 17046683694) (lf 1564843) (lf 1564843)) (node (lf 6510338081) (lf 1044942876092203076) (lf 6510338081) (lf 6510338081)) (node (lf 3211553) (lf 1071984268622545000) (lf 3211553) (lf 3211553))) (node (node (lf 18143888187405) (lf 7895918118056491204636) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412670172895966150788) (lf 9371909876321398472788) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 114358336356360) (lf 16040927463) (lf 16040927463)) (lf 3178841))) (node (node (node (lf 2617434119) (lf 89620801191966) (lf 2617434119) (lf 2617434119)) (node (lf 11068316684945203691532) (lf 8265060166213724373022) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14295916691) (lf 114359612375060) (lf 14295916691) (lf 14295916691)) (node (lf 1135041812513980628) (lf 8781695096670051434518) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1712269) (lf 954875284275494988) (lf 1712269) (lf 1712269)) (node (lf 93696104730989123407855654) (lf 918833285130780716) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056415) (lf 1062939682415673380) (lf 2056415) (lf 2056415)) (node (lf 17249067233) (lf 1071971071530221604) (lf 17249067233) (lf 17249067233))) (node (node (lf 100615985488007) (lf 963853888912719896) (lf 100615985488007) (lf 100615985488007)) (node (lf 2072765) (lf 117659824472116) (lf 2072765) (lf 2072765)) (node (lf 106994141370981130044981282) (lf 1130534361642156102) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506477)) (node (node (lf 86441664369572614550798358) (lf 918820090991181852) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 57729259986953) (lf 1130480481410842632) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108541542600) (lf 9445480638052814864392) (lf 128108541542600) (lf 128108541542600)) (lf 3162467)))) (node (node (node (node (lf 1106053) (lf 3309943) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 7822239228152575868956) (lf 1368227) (lf 1368227)) (node (lf 1044949476249731208) (lf 1130531058946473992) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 138554371817700) (lf 9445795890026731372552) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9740205152083657170948) (lf 112163272884264) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16308936883) (lf 360488) (lf 16308936883) (lf 16308936883)) (node (lf 5839151175) (lf 1044920335768289302) (lf 5839151175) (lf 5839151175)) (node (lf 1144050111280365782) (lf 1153022668266995744) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 83418980840616371656237060) (lf 1135030264486920288) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1515577) (lf 1135030259721961516) (lf 1515577) (lf 1515577)) (node (lf 15101305037) (lf 1062940781927301158) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 9445777892120896274470) (lf 3211529) (lf 3211529))) (node (node (lf 18143619751945) (lf 9297978751853001097240) (lf 18143619751945) (lf 18143619751945)) (node (lf 2105533) (lf 138550679928886) (lf 2105533) (lf 2105533)) (node (lf 7047258149) (lf 1153049058358591592) (lf 7047258149) (lf 7047258149)) (lf 3506491))) (node (node (node (lf 1409359877) (lf 3473791) (lf 1409359877) (lf 1409359877)) (node (lf 56628003282983) (lf 9371909845535072895004) (lf 56628003282983) (lf 56628003282983)) (node (lf 112713566560397) (lf 138002669076492) (lf 112713566560397) (lf 112713566560397)) (node (lf 17047609574) (lf 936838891976294414) (lf 17047609574) (lf 17047609574))) (node (node (lf 7453250302387237781643) (lf 360483) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025196665124454420) (lf 954873077803057192) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839167561) (lf 108862053597216) (lf 5839167561) (lf 5839167561)) (node (lf 114852675792889672121417788) (lf 1071984262045827104) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 117110136283269) (lf 7379400274593406222360) (lf 117110136283269) (lf 117110136283269)) (node (lf 1007677) (lf 13690830894) (lf 1007677) (lf 1007677)) (node (lf 6376054815) (lf 1062950677531951160) (lf 6376054815) (lf 6376054815)) (node (lf 3375389) (lf 8560181070686570725444) (lf 3375389) (lf 3375389))) (node (node (lf 828746454143238280) (lf 9371909843336049639448) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 97926681079912863791333380) (lf 9298113888429124780108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 1130538762775740532) (lf 15369543845) (lf 15369543845)) (lf 3457357))) (node (node (node (lf 11074183301) (lf 89620667023388) (lf 11074183301) (lf 11074183301)) (node (lf 31338833158153) (lf 1144001175226777630) (lf 31338833158153) (lf 31338833158153)) (node (lf 1504262754990112782) (lf 1098963530759962638) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 2007157) (lf 1153035863749296148) (lf 2007157) (lf 2007157))) (node (node (lf 3154239499) (lf 12215148598) (lf 3154239499) (lf 3154239499)) (node (lf 9002839869819446395028) (lf 1135030259721961512) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778315) (lf 747687706351681572) (lf 778315) (lf 778315)) (node (lf 9445881521099734106334) (lf 9445480653445977653284) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 84023517546408279848181766) (lf 9371657641756916432920) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1466523) (lf 100067638165556) (lf 1466523) (lf 1466523)) (node (lf 141302345490641) (lf 1071964473856475204) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309861) (lf 1108016364176457838) (lf 3309861) (lf 3309861))) (node (node (lf 85837127663781805736280076) (lf 9371657643955939688476) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118210990497927) (lf 9372081013107238862932) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577847527) (lf 6125057697579801018376) (lf 16577847527) (lf 16577847527)) (lf 3342681))) (node (node (node (lf 10134560903) (lf 89620801241118) (lf 10134560903) (lf 10134560903)) (node (lf 90673421238057828838834188) (lf 7896161313535881281566) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7852433477) (lf 1062934734143586324) (lf 7852433477) (lf 7852433477)) (node (lf 9298262528114529304756) (lf 114360215437344) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3422740499) (lf 1135019264605519939) (lf 3422740499) (lf 3422740499)) (node (lf 101717107957927) (lf 12080021548) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728667) (lf 1071946879522947108) (lf 1728667) (lf 1728667)) (node (lf 3187075) (lf 8707908128071660404772) (lf 3187075) (lf 3187075))) (node (node (lf 6715326495144419672198) (lf 1143997876691894296) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564735) (lf 9371954894725486215220) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 127557308735592) (lf 1876163) (lf 1876163)) (lf 3440943)) (node (node (lf 999886538786652302) (lf 10469343260) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 7047028745) (lf 698140414741495816) (lf 7047028745) (lf 7047028745)) (node (lf 7449976939) (lf 9445561702846107680776) (lf 7449976939) (lf 7449976939)) (lf 3178857)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 9297978754052024352796) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758980235) (lf 1130534357481406472) (lf 13758980235) (lf 13758980235)) (node (lf 138554371768524) (lf 114358604791820) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 10268778629) (lf 138551552344104) (lf 10268778629) (lf 10268778629)) (node (lf 31339638579237) (lf 819754091852234792) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426780905495) (lf 1071941933532561430) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144050110474928310) (lf 1062957271447273504) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 99516339626131) (lf 16913031292) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339638497305) (lf 1144052852273938476) (lf 31339638497305) (lf 31339638497305)) (node (lf 16980353237) (lf 1098969578946330662) (lf 16980353237) (lf 16980353237)) (node (lf 3326217) (lf 9076870032243798425638) (lf 3326217) (lf 3326217))) (node (node (lf 3825410069) (lf 109961363914776) (lf 3825410069) (lf 3825410069)) (node (lf 581699) (lf 9298077857433082495048) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 1130537662727225452) (lf 7852564549) (lf 7852564549)) (lf 3178821))) (node (node (node (lf 2483134469) (lf 711652308504789016) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 138548935098396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306960629957) (lf 1098963530625744908) (lf 130306960629957) (lf 130306960629957)) (node (lf 8657936489) (lf 9076861011850404134926) (lf 8657936489) (lf 8657936489))) (node (node (lf 42334217805837) (lf 139651063988268) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702591025331) (lf 1135017065582231592) (lf 134702591025331) (lf 134702591025331)) (node (lf 5839069209) (lf 138004279394336) (lf 5839069209) (lf 5839069209)) (node (lf 9445872513900345000124) (lf 1108015258624950304) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7822230218758660702340) (lf 9297861658262689251352) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 417835) (lf 1144030862041055278) (lf 417835) (lf 417835)) (node (lf 15101321431) (lf 1130534360702631992) (lf 15101321431) (lf 15101321431)) (node (lf 3490077) (lf 9003074065242245660740) (lf 3490077) (lf 3490077))) (node (node (lf 237595) (lf 138548666662936) (lf 237595) (lf 237595)) (node (lf 112713432342661) (lf 123158993305676) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274567) (lf 666607513789169672) (lf 7047274567) (lf 7047274567)) (lf 3408207))) (node (node (node (lf 1105927) (lf 954870333855924252) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 7896017198347805163550) (lf 1400875) (lf 1400875)) (node (lf 14027432137) (lf 738675560972320788) (lf 14027432137) (lf 14027432137)) (node (lf 13724904574675183108148) (lf 828744798566613014) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10671480967) (lf 1144014369366499382) (lf 10671480967) (lf 10671480967)) (node (lf 34638441930791) (lf 1144052852273938472) (lf 34638441930791) (lf 34638441930791)) (node (lf 104576584825608356753915930) (lf 882795697320525860) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9408965512754617893054) (lf 8781478931584518651940) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 87421443301511) (lf 1008889885857480728) (lf 87421443301511) (lf 87421443301511)) (node (lf 4094074925) (lf 9371846808334429126708) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564942032) (lf 1107993270875504708) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227943) (lf 9445804950002544263272) (lf 3227943) (lf 3227943))) (node (node (lf 846763051944411276) (lf 954848888546983964) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8486466154191170060422) (lf 138552827412566) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 8707601867903835865096) (lf 16577781927) (lf 16577781927)) (lf 3490139))) (node (node (node (lf 11208351879) (lf 963857187447791646) (lf 11208351879) (lf 11208351879)) (node (lf 61026049777679) (lf 117658348077086) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726246480931749908) (lf 1098963531162615828) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 65428660084791) (lf 1107975676205760544) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 12013707411) (lf 963886881576763476) (lf 12013707411) (lf 12013707411)) (node (lf 135802505339063) (lf 1135007169977434156) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810525) (lf 1153011674963247140) (lf 1810525) (lf 1810525)) (node (lf 3285391) (lf 9076861023945032040484) (lf 3285391) (lf 3285391))) (node (node (lf 7896026205551489900678) (lf 10200924184) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228243487) (lf 109963377180726) (lf 4228243487) (lf 4228243487)) (node (lf 1892547) (lf 138004682899566) (lf 1892547) (lf 1892547)) (lf 3424565)) (node (node (lf 18144022470681) (lf 954848888547033116) (lf 18144022470681) (lf 18144022470681)) (node (lf 128107132035271) (lf 1130493675550572552) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943787) (lf 8781532959386884407304) (lf 16040943787) (lf 16040943787)) (lf 3342697)))) (node (node (node (node (lf 1597575) (lf 3441021) (lf 1597575) (lf 1597575)) (node (lf 98967120789636) (lf 8265060165114212745244) (lf 98967120789636) (lf 98967120789636)) (node (lf 12249124504285601153092) (lf 1130538755527983112) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8523735087) (lf 936838891842076684) (lf 8523735087) (lf 8523735087))) (node (node (lf 900803497552822404) (lf 100066497314860) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 33538930286629) (lf 1008905279020367912) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804116066455) (lf 1153059503383511062) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072827) (lf 114362497417248) (lf 2072827) (lf 2072827))) (node (node (lf 99516339658901) (lf 1144052854756982908) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416639157) (lf 900819985864507438) (lf 12416639157) (lf 12416639157)) (node (lf 16980353181) (lf 1153059504457252902) (lf 16980353181) (lf 16980353181)) (node (lf 3244303) (lf 1071971072872398904) (lf 3244303) (lf 3244303))) (node (node (lf 3825410057) (lf 9298077831044803428376) (lf 3825410057) (lf 3825410057)) (node (lf 1630403) (lf 117661166649416) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 1130538762238869612) (lf 16443580645) (lf 16443580645)) (lf 3342661))) (node (node (node (lf 4630814725) (lf 918841536568459288) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981061849222) (lf 86864505929758) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707800064226900869260) (lf 698140415144149006) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 202318730346600) (lf 114359141662740) (lf 202318730346600) (lf 202318730346600))) (node (node (lf 13758472331) (lf 1335342) (lf 13758472331) (lf 13758472331)) (node (lf 103916265447573) (lf 13690830888) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510157849) (lf 135247849324571) (lf 6510157849) (lf 6510157849)) (node (lf 70927023792239) (lf 1108019656671526944) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 30238650343447) (lf 711652307095502872) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548459) (lf 15033172014) (lf 1548459) (lf 1548459)) (node (lf 14967038111) (lf 1153059505665212472) (lf 14967038111) (lf 14967038111)) (node (lf 3440927) (lf 1071971073811923014) (lf 3440927) (lf 3440927))) (node (node (lf 1302683) (lf 711654505984540700) (lf 1302683) (lf 1302683)) (node (lf 8412670172896167502018) (lf 139651667968076) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927719) (lf 738665108095631368) (lf 7449927719) (lf 7449927719)) (lf 3375445))) (node (node (node (lf 4764803079) (lf 13087506460) (lf 4764803079) (lf 4764803079)) (node (lf 128654337392778) (lf 8264961087021922041886) (lf 128654337392778) (lf 128654337392778)) (node (lf 1728595) (lf 1130504671472320532) (lf 1728595) (lf 1728595)) (node (lf 139104664461525) (lf 1153003976569126934) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14026924169) (lf 13423108168) (lf 14026924169) (lf 14026924169)) (node (lf 65424633258023) (lf 117653515911212) (lf 65424633258023) (lf 65424633258023)) (node (lf 2056413) (lf 114360216412196) (lf 2056413) (lf 2056413)) (node (lf 8658083937) (lf 936857585150640164) (lf 8658083937) (lf 8658083937))) (node (node (lf 118207768879239) (lf 819738698689380376) (lf 118207768879239) (lf 118207768879239)) (node (lf 8389107757) (lf 7896161325630509187124) (lf 8389107757) (lf 8389107757)) (node (lf 942181) (lf 1044943975603830854) (lf 942181) (lf 942181)) (node (lf 3375405) (lf 9445831973799331790956) (lf 3375405) (lf 3375405))) (node (node (lf 8117414155484147122316) (lf 1134992876326158364) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259987013) (lf 9372081019704308629600) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282128667113555558440) (lf 936839991085285384) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3408225))) (node (node (node (lf 13356032135) (lf 1134996726899245086) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 138549069316126) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 134704470204565) (lf 85222217744406) (lf 134704470204565) (lf 134704470204565)) (node (lf 13798732086116386258998) (lf 1044926379994693664) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1220629) (lf 14362632278) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 954875276826345516) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321693) (lf 882796796832153638) (lf 6510321693) (lf 6510321693)) (node (lf 3350935) (lf 936849888703348774) (lf 3350935) (lf 3350935))) (node (node (lf 13745439023113) (lf 7527082313574408159256) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564831) (lf 116560447045686) (lf 1564831) (lf 1564831)) (node (lf 1925283) (lf 1062977065811017832) (lf 1925283) (lf 1925283)) (lf 3178809)) (node (node (lf 1297054836638056472) (lf 1134992876326207516) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 114912455598217) (lf 1130504670667014152) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693613) (lf 1062963870396416008) (lf 7315693613) (lf 7315693613)) (lf 3457393))))) (node (node (node (node (node (lf 155653) (lf 3162487) (lf 155653) (lf 155653)) (node (lf 352291) (lf 8264952078723155656732) (lf 352291) (lf 352291)) (node (lf 8560226109437932765320) (lf 114359612276744) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127639757) (lf 8781713103371979554824) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9740205152082650513412) (lf 13086605352) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7717953587) (lf 116553870049320) (lf 7717953587) (lf 7717953587)) (node (lf 9003002017000365523092) (lf 882790749182656534) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310323415) (lf 114361557778464) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 46732801187861) (lf 15033172035) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 14362001452) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241755165) (lf 138002669289510) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 1062963872409681958) (lf 3547567) (lf 3547567))) (node (node (lf 31337759301641) (lf 7896026202248525037592) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564857) (lf 123157516910646) (lf 1564857) (lf 1564857)) (node (lf 7315726437) (lf 1130537662458789992) (lf 7315726437) (lf 7315726437)) (lf 3391803))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 9371900838335818137628) (lf 1368103) (lf 1368103)) (node (lf 12249124504285601103884) (lf 747682759690207244) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139654017663206) (lf 8781713105571002810380) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 13624254603) (lf 117653515894819) (lf 13624254603) (lf 13624254603)) (node (lf 93089501971846011145191444) (lf 1135007169977434152) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1108007568553853078) (lf 107756703186971) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926889558125) (lf 130855843250208) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 99516339626117) (lf 702645107706527768) (lf 99516339626117) (lf 99516339626117)) (node (lf 516157) (lf 13422362670) (lf 516157) (lf 516157)) (node (lf 6510338079) (lf 138002669436984) (lf 6510338079) (lf 6510338079)) (node (lf 3162391) (lf 9076870042139403075640) (lf 3162391) (lf 3162391))) (node (node (lf 828746454143238280) (lf 8265105198911463276568) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 55531042086981) (lf 139651399532616) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676901) (lf 1108016360619688046) (lf 15906676901) (lf 15906676901)) (lf 3342663))) (node (node (node (lf 10000375941) (lf 89620666974236) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174537) (lf 1008893184392396830) (lf 31338833174537) (lf 31338833174537)) (node (lf 1504262754990112838) (lf 138002669092878) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 16577896691) (lf 936838892378947604) (lf 16577896691) (lf 16577896691))) (node (node (lf 918820095354028164) (lf 12080144436) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 6936804533563976614036) (lf 14362001448) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1549291054011318296) (lf 140746079297568) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 141304358953199) (lf 8560036937906308562980) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 84022336846697872777953286) (lf 8264852997332330070040) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564827) (lf 1144052852273938478) (lf 1564827) (lf 1564827)) (node (lf 8657838173) (lf 1130531062973005892) (lf 8657838173) (lf 8657838173)) (node (lf 3244321) (lf 1071986467645800556) (lf 3244321) (lf 3244321))) (node (node (lf 33537319477261) (lf 8264852999531353325596) (lf 33537319477261) (lf 33537319477261)) (node (lf 1630279) (lf 123159530176596) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 1044909887320227848) (lf 16577798375) (lf 16577798375)) (lf 3211609))) (node (node (node (lf 4764917767) (lf 86865915215902) (lf 4764917767) (lf 4764917767)) (node (lf 11068532865973856059428) (lf 112160789856286) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14430134419) (lf 138002669142036) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513980596) (lf 9076861016248450646038) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1712265) (lf 13690830915) (lf 1712265) (lf 1712265)) (node (lf 93696104730989123407855638) (lf 954862082686615596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826971) (lf 1130533259848810532) (lf 1826971) (lf 1826971)) (node (lf 17249050849) (lf 1098992669294493732) (lf 17249050849) (lf 17249050849))) (node (node (lf 118208171532423) (lf 1008889885857513496) (lf 118208171532423) (lf 118208171532423)) (node (lf 12685058205) (lf 9298122882434240004148) (lf 12685058205) (lf 12685058205)) (node (lf 1892581) (lf 1130537660177088582) (lf 1892581) (lf 1892581)) (lf 3522861)) (node (node (lf 86441664369572614550798350) (lf 954848888547016732) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 7047028805) (lf 698136016694919176) (lf 7047028805) (lf 7047028805)) (node (lf 15638249672) (lf 936849886690082824) (lf 15638249672) (lf 15638249672)) (lf 3195235)))) (node (node (node (node (lf 1138821) (lf 3342711) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 7896026204447548293148) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 1062934733338279944) (lf 1663051) (lf 1663051)) (node (lf 130307833233612) (lf 9076870015751124008968) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10268778631) (lf 123156241842216) (lf 10268778631) (lf 10268778631)) (node (lf 12282388627) (lf 123151745138728) (lf 12282388627) (lf 12282388627)) (node (lf 7986667591) (lf 1130531059885998102) (lf 7986667591) (lf 7986667591)) (node (lf 1144050111280365750) (lf 891820483057057824) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 86321931657363) (lf 1144037461594194016) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772813353) (lf 1144037459110920236) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980386013) (lf 1130533259983028262) (lf 16980386013) (lf 16980386013)) (node (lf 3227913) (lf 8781713119864653971494) (lf 3227913) (lf 3227913))) (node (node (lf 2214797333) (lf 9371765728147973521432) (lf 2214797333) (lf 2214797333)) (node (lf 2105529) (lf 139650191573046) (lf 2105529) (lf 2105529)) (node (lf 7852630117) (lf 1153059508886437992) (lf 7852630117) (lf 7852630117)) (lf 3522875))) (node (node (node (lf 2483101701) (lf 3506559) (lf 2483101701) (lf 2483101701)) (node (lf 88858040197222780681601030) (lf 123155772080156) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121510062301381) (lf 1044920335097200652) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449976937) (lf 1044949472289554446) (lf 7449976937) (lf 7449976937))) (node (node (lf 1155085) (lf 548908) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593222676) (lf 963880277192015912) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5839167513) (lf 138001997414432) (lf 5839167513) (lf 5839167513)) (node (lf 114852565098911132447113276) (lf 1108013059601661984) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6641530511650192507012) (lf 7526974227183351070744) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 516147) (lf 1135019264605519918) (lf 516147) (lf 516147)) (node (lf 1040479) (lf 1130533261190987832) (lf 1040479) (lf 1040479)) (node (lf 3391773) (lf 1044949475913433156) (lf 3391773) (lf 3391773))) (node (node (lf 101165338640520) (lf 123155503644696) (lf 101165338640520) (lf 101165338640520)) (node (lf 97926681115941660810297348) (lf 9371900864724097204300) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 1153059509691744372) (lf 1892455) (lf 1892455)) (lf 3490125))) (node (node (node (lf 13221666949) (lf 85766403637276) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999397) (lf 1008893184392413214) (lf 57728185999397) (lf 57728185999397)) (node (lf 1504262754990080014) (lf 1153059502846640142) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 68727329169461) (lf 9076861015148939018260) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3154370575) (lf 12214362166) (lf 3154370575) (lf 3154370575)) (node (lf 9002857885867424645268) (lf 1144037459110920232) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778267) (lf 1130494776941264932) (lf 778267) (lf 778267)) (node (lf 9445881521099734106302) (lf 936849888569131044) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 87421443301523) (lf 83565836828696) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056371) (lf 9297978767246163886132) (lf 2056371) (lf 2056371)) (node (lf 141302345474257) (lf 1130534361507938372) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326245) (lf 1153052360450244718) (lf 3326245) (lf 3326245))) (node (node (lf 85837127663780156267462668) (lf 85764860084252) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1035945575462789314) (lf 123159664394326) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911047) (lf 6789140484234552836104) (lf 16040911047) (lf 16040911047)) (lf 3359067))) (node (node (node (lf 11208302727) (lf 810737553727979550) (lf 11208302727) (lf 11208302727)) (node (lf 11068532865973856010252) (lf 116558836432926) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5704818709) (lf 1130533258775068692) (lf 5704818709) (lf 5704818709)) (node (lf 1135041811574325428) (lf 1044925280483049504) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5570224147) (lf 1135019269370642508) (lf 5570224147) (lf 5570224147)) (node (lf 101717107957911) (lf 1135006070465789996) (lf 101717107957911) (lf 101717107957911)) (node (lf 2056395) (lf 1130534359360454692) (lf 2056395) (lf 2056395)) (node (lf 3195139) (lf 9445777891021384646692) (lf 3195139) (lf 3195139))) (node (node (lf 7895918115861830975622) (lf 819738698689396760) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228309039) (lf 138550545711156) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 138004280246376) (lf 1876131) (lf 1876131)) (lf 3457327)) (node (node (lf 999903581552459926) (lf 1134992876326191132) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 114912455614661) (lf 1130485978969063432) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040960235) (lf 7305793433487435923464) (lf 16040960235) (lf 16040960235)) (lf 3211625)))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 1138823) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 109961632350236) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1053954476615417994) (lf 1098963530357309448) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1957999) (lf 1062926485121400844) (lf 1957999) (lf 1957999))) (node (node (lf 13490004101) (lf 139648916504616) (lf 13490004101) (lf 13490004101)) (node (lf 64325255864371) (lf 900818886352863272) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038389123694614) (lf 1098963531296833558) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9372058511608756486326) (lf 1098986069003108384) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 117108525670547) (lf 17046986878) (lf 117108525670547) (lf 117108525670547)) (node (lf 11511025036863824265240) (lf 1008905279020367918) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14832803997) (lf 1130537658029604902) (lf 14832803997) (lf 14832803997)) (node (lf 3178765) (lf 9445804913718660546598) (lf 3178765) (lf 3178765))) (node (node (lf 31338296188937) (lf 9298059816646293913624) (lf 31338296188937) (lf 31338296188937)) (node (lf 614467) (lf 116561655005256) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 1108015258624950299) (lf 7852564517) (lf 7852564517)) (lf 3195205))) (node (node (node (lf 4630618117) (lf 89620398538776) (lf 4630618117) (lf 4630618117)) (node (lf 100066766635142) (lf 139648446742556) (lf 100066766635142) (lf 100066766635142)) (node (lf 130305886822541) (lf 1107970729880502284) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657395038999380072) (lf 675621310113693716) (lf 1657395038999380072) (lf 1657395038999380072))) (node (node (lf 9887797112474035109892) (lf 98966985670702) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 134702322573477) (lf 1144024264971190312) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510256201) (lf 129752774836256) (lf 6510256201) (lf 6510256201)) (node (lf 9445872513899808129212) (lf 1153051255569743904) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7822230220957683957892) (lf 9371648634557661675544) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 94905178124558540946620442) (lf 14362001454) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17114603743) (lf 1130537659237564472) (lf 17114603743) (lf 17114603743)) (node (lf 3522845) (lf 9076861041537218084932) (lf 3522845) (lf 3522845))) (node (node (lf 253979) (lf 139648178307096) (lf 253979) (lf 253979)) (node (lf 117111478853765) (lf 9298167931624653324364) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 6789068426640514777096) (lf 7047274535) (lf 7047274535)) (lf 3457359))) (node (node (node (lf 1006706695) (lf 963856087935901724) (lf 1006706695) (lf 1006706695)) (node (lf 3154485291) (lf 8264952079822667284510) (lf 3154485291) (lf 3154485291)) (node (lf 15101206733) (lf 1130493676355878932) (lf 15101206733) (lf 15101206733)) (node (lf 13724936101521842143284) (lf 891795194289324054) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 86871016292486) (lf 918844288233209928) (lf 86871016292486) (lf 86871016292486)) (node (lf 31339772698647) (lf 109955994992684) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827037) (lf 1130511269615927332) (lf 1827037) (lf 1827037)) (node (lf 2105473) (lf 9002839860469435924516) (lf 2105473) (lf 2105473))) (node (node (lf 100615985504407) (lf 10200875032) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094074909) (lf 8265060178308352278580) (lf 4094074909) (lf 4094074909)) (node (lf 140752589668560) (lf 1130538759554515012) (lf 140752589668560) (lf 140752589668560)) (node (lf 3260711) (lf 9076870070726705397868) (lf 3260711) (lf 3260711))) (node (node (lf 990878240020267148) (lf 963856087935942684) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1035945575395639430) (lf 139652339056726) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 8781388844198808289288) (lf 15503777959) (lf 15503777959)) (lf 3539291))) (node (node (node (lf 13355835527) (lf 10603487262) (lf 13355835527) (lf 13355835527)) (node (lf 11142112669538808283150) (lf 123155906297886) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 134704470319301) (lf 1130537656821645332) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975031351) (lf 1153011673150554144) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12013723795) (lf 14227767363) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 918844280247222316) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321749) (lf 1153059504323035172) (lf 6510321749) (lf 6510321749)) (node (lf 3293443) (lf 9445795905419894161444) (lf 3293443) (lf 3293443))) (node (node (lf 7896026205551422750854) (lf 1134990677302951960) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8523341871) (lf 7822338321638029361206) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 138005085552756) (lf 1892515) (lf 1892515)) (lf 3359031)) (node (node (lf 53328528793629) (lf 963856087935991836) (lf 53328528793629) (lf 53328528793629)) (node (lf 114912455614601) (lf 747682759421771784) (lf 114912455614601) (lf 114912455614601)) (node (lf 15772246187) (lf 936857583271591944) (lf 15772246187) (lf 15772246187)) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 3473789) (lf 1204363) (lf 1204363)) (node (lf 125356406513826) (lf 112160655638556) (lf 125356406513826) (lf 125356406513826)) (node (lf 12249052438445024641036) (lf 1153006725885853704) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 909359) (lf 8781388846397831544844) (lf 909359) (lf 909359))) (node (node (lf 1138699) (lf 109964249595948) (lf 1138699) (lf 1138699)) (node (lf 31339638464533) (lf 12080021544) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951430) (lf 90170355646496) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2089211) (lf 1044943972181000224) (lf 2089211) (lf 2089211))) (node (node (lf 117108525703317) (lf 1144052852273938499) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107974297) (lf 954863182198259758) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826911) (lf 882806692436803640) (lf 1826911) (lf 1826911)) (node (lf 3522835) (lf 8707908139066776682552) (lf 3522835) (lf 3522835))) (node (node (lf 84122774184073) (lf 9371864807339775852568) (lf 84122774184073) (lf 84122774184073)) (node (lf 1663171) (lf 123158724870216) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 1153059509154873452) (lf 15638241477) (lf 15638241477)) (lf 3162439))) (node (node (node (lf 9463472261) (lf 10939990040) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 1008893184392364062) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854109071898132620) (lf 738675560569667598) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 202318730330216) (lf 1062930883167911956) (lf 202318730330216) (lf 202318730330216))) (node (node (lf 10537246853) (lf 548910) (lf 10537246853) (lf 10537246853)) (node (lf 101716973625493) (lf 963886874261880872) (lf 101716973625493) (lf 101716973625493)) (node (lf 1549291054145634376) (lf 135250333057056) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 115457138711704186634747998) (lf 1153055653616320544) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 47830836387863) (lf 6641539518842936737816) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548443) (lf 1135030259721961518) (lf 1548443) (lf 1548443)) (node (lf 17114587295) (lf 891820488761327684) (lf 17114587295) (lf 17114587295)) (node (lf 3473695) (lf 9076861042636729712710) (lf 3473695) (lf 3473695))) (node (node (lf 1269907) (lf 711654506118758428) (lf 1269907) (lf 1269907)) (node (lf 7822338331541218279556) (lf 9372081008709192351820) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986798663) (lf 747672307484590088) (lf 7986798663) (lf 7986798663)) (lf 3539285))) (node (node (node (lf 1543626759) (lf 1134996726765027356) (lf 1543626759) (lf 1543626759)) (node (lf 24741897609229) (lf 100066161770526) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 882790749048438804) (lf 5839167571) (lf 5839167571)) (node (lf 139104664461493) (lf 936838892513165334) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1712271) (lf 13422362691) (lf 1712271) (lf 1712271)) (node (lf 65424633258007) (lf 123151745138732) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810587) (lf 138002669273124) (lf 1810587) (lf 1810587)) (node (lf 8658067553) (lf 8781541981979301953572) (lf 8658067553) (lf 8658067553))) (node (node (lf 118209782161559) (lf 900803493190008856) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107741) (lf 116560312827956) (lf 8389107741) (lf 8389107741)) (node (lf 827459) (lf 1130531063107223622) (lf 827459) (lf 827459)) (node (lf 3391789) (lf 9445840980998586548332) (lf 3391789) (lf 3391789))) (node (node (lf 1302559) (lf 1144000075715117084) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 139654889193596) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108541542600) (lf 8560036922513145774088) (lf 128108541542600) (lf 128108541542600)) (lf 3473761))) (node (node (node (lf 7305658333200028598407) (lf 1134993975838007326) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142328850567594819598) (lf 139648580960286) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1098999269653364932) (lf 137998775877654) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13798700558169410289718) (lf 1062940778772611104) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 46731190509587) (lf 14362001475) (lf 46731190509587) (lf 46731190509587)) (node (lf 135801968418967) (lf 1008918473160097836) (lf 135801968418967) (lf 135801968418967)) (node (lf 6241820749) (lf 1130511269750145062) (lf 6241820749) (lf 6241820749)) (node (lf 3416479) (lf 8560118003799113007142) (lf 3416479) (lf 3416479))) (node (node (lf 31337759301653) (lf 7896017195049270280216) (lf 31337759301653) (lf 31337759301653)) (node (lf 2089151) (lf 9371900852629469298742) (lf 2089151) (lf 2089151)) (node (lf 1990851) (lf 1130533264412213352) (lf 1990851) (lf 1990851)) (lf 3211577)) (node (node (lf 1297089471455674392) (lf 1144000075715166236) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 128106595131529) (lf 882790748243132424) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389501005) (lf 1071971069651173384) (lf 8389501005) (lf 8389501005)) (lf 3482023))))) (node (node (node (node (node (lf 548871) (lf 3252619) (lf 548871) (lf 548871)) (node (lf 417827) (lf 98966515908636) (lf 417827) (lf 417827)) (node (lf 1044945627757707400) (lf 138002669043720) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127590605) (lf 9003074032256896827400) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 79791760605869319544422404) (lf 100066497314856) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12282405043) (lf 117653515894824) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653250196) (lf 1130511268676403222) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204310323383) (lf 1044936275599491104) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 83418980732527781374738436) (lf 15033983072) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651925142) (lf 1144031961552699436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369885) (lf 1044926383417786406) (lf 8389369885) (lf 8389369885)) (node (lf 3383707) (lf 1153035864957255718) (lf 3383707) (lf 3383707))) (node (node (lf 1677910025) (lf 8264961083723387158552) (lf 1677910025) (lf 1677910025)) (node (lf 2105535) (lf 9298167919530025418806) (lf 2105535) (lf 2105535)) (node (lf 7852597349) (lf 1108013062084804712) (lf 7852597349) (lf 7852597349)) (lf 3440955))) (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 117658213859356) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912724082885) (lf 882790748511567884) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040935654) (lf 9076861010750892507148) (lf 16040935654) (lf 16040935654))) (node (node (lf 11476787339) (lf 123151745122339) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337380) (lf 1144014369366392872) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 107762541953056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419772) (lf 135253889826848) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 117108525670533) (lf 702645107840745496) (lf 117108525670533) (lf 117108525670533)) (node (lf 499755) (lf 954875276826345518) (lf 499755) (lf 499755)) (node (lf 778327) (lf 1044936279022436408) (lf 778327) (lf 778327)) (node (lf 3277079) (lf 9445804923614265196600) (lf 3277079) (lf 3277079))) (node (node (lf 84122707067016) (lf 117657945423896) (lf 84122707067016) (lf 84122707067016)) (node (lf 46734412128261) (lf 9372081006510169096264) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547845) (lf 1130538762373087342) (lf 16443547845) (lf 16443547845)) (lf 3375437))) (node (node (node (lf 11074117765) (lf 107212853018652) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999399) (lf 10603560990) (lf 57728185999399) (lf 57728185999399)) (node (lf 1504253957554880526) (lf 1044920335231418382) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 16443662515) (lf 1062963871201722388) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 1144013269854871604) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759972) (lf 1144031961552699432) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778333) (lf 140754333728800) (lf 778333) (lf 778333)) (node (lf 140204310388959) (lf 8707610890496253411364) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 84023517438318590189256710) (lf 86871619387416) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 2056383) (lf 7527091336166825705524) (lf 2056383) (lf 2056383)) (node (lf 8657838113) (lf 1062957274601717828) (lf 8657838113) (lf 8657838113)) (node (lf 3195173) (lf 1108015264664830060) (lf 3195173) (lf 3195173))) (node (node (lf 51129505521677) (lf 86871887822876) (lf 51129505521677) (lf 51129505521677)) (node (lf 5839069255) (lf 138552693194836) (lf 5839069255) (lf 5839069255)) (node (lf 15638257863) (lf 1071931485487104008) (lf 15638257863) (lf 15638257863)) (lf 3277145))) (node (node (node (lf 4765048839) (lf 107212987236382) (lf 4765048839) (lf 4765048839)) (node (lf 11068532857727317475340) (lf 9298077834343338311710) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1744981) (lf 1044920335634071572) (lf 1744981) (lf 1744981)) (node (lf 1135041812513849524) (lf 747687700647411744) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 114358739894408) (lf 13691805772) (lf 114358739894408) (lf 114358739894408)) (node (lf 93696104703966975552176150) (lf 963869282075574316) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728715) (lf 1071946878649925659) (lf 1728715) (lf 1728715)) (node (lf 141304291885280) (lf 1107999868549251108) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 118209782210711) (lf 10200907800) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091061) (lf 123157382692916) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 1130538759688732742) (lf 1925349) (lf 1925349)) (lf 3359023)) (node (node (lf 86441664369572064459407374) (lf 963856087935975452) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4899512329) (lf 698139315229851656) (lf 4899512329) (lf 4899512329)) (node (lf 15638233288) (lf 8560117987306438590472) (lf 15638233288) (lf 15638233288)) (lf 3309923)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 8264961085922410414108) (lf 1466531) (lf 1466531)) (node (lf 630859) (lf 1130533257969762312) (lf 630859) (lf 630859)) (node (lf 138554371817676) (lf 8781289767206029213708) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 13490004103) (lf 1335336) (lf 13490004103) (lf 13490004103)) (node (lf 8929043885775664726162) (lf 376872) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839052823) (lf 1062934734277804054) (lf 5839052823) (lf 5839052823)) (node (lf 1144050111280234678) (lf 114362363183136) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 99516071190675) (lf 1144037463741677664) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772813337) (lf 16912449580) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101304989) (lf 1071947981182058534) (lf 15101304989) (lf 15101304989)) (node (lf 3260681) (lf 9076861025044543668262) (lf 3260681) (lf 3260681))) (node (node (lf 31337759285257) (lf 7527172385566955733016) (lf 31337759285257) (lf 31337759285257)) (node (lf 140750240579768) (lf 7822338331533634011208) (lf 140750240579768) (lf 140750240579768)) (node (lf 7315693637) (lf 1130534364192292972) (lf 7315693637) (lf 7315693637)) (lf 3350935))) (node (node (node (lf 4630585349) (lf 3539327) (lf 4630585349) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 9298167905236374257692) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306155323589) (lf 1130531059214909452) (lf 130306155323589) (lf 130306155323589)) (node (lf 8657952877) (lf 1071971070053826574) (lf 8657952877) (lf 8657952877))) (node (node (lf 24740957888523) (lf 138549404860460) (lf 24740957888523) (lf 24740957888523)) (node (lf 101716973740197) (lf 1008916274136809512) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510272585) (lf 13959913504) (lf 6510272585) (lf 6510272585)) (node (lf 141304224719085) (lf 1153049056546455584) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7822122132367603810436) (lf 7895909108658213191704) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 516139) (lf 14227767342) (lf 516139) (lf 516139)) (node (lf 778271) (lf 1071957873766367259) (lf 778271) (lf 778271)) (node (lf 3440925) (lf 1062963874422947908) (lf 3440925) (lf 3440925))) (node (node (lf 101165338624136) (lf 9298167903037351002136) (lf 101165338624136) (lf 101165338624136)) (node (lf 117111747322053) (lf 117661435084876) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449944167) (lf 1153059509825962102) (lf 7449944167) (lf 7449944167)) (lf 3539277))) (node (node (node (lf 13221798021) (lf 918820090991370268) (lf 13221798021) (lf 13221798021)) (node (lf 57727112224777) (lf 10603577374) (lf 57727112224777) (lf 57727112224777)) (node (lf 12322920488879004368910) (lf 698140415546802196) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 13724936101522781798484) (lf 738672804677025814) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 9961448981879698046982) (lf 1135007172595253302) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1499191) (lf 16912449576) (lf 1499191) (lf 1499191)) (node (lf 1007691) (lf 828752501791981604) (lf 1007691) (lf 1007691)) (node (lf 9445881521099733975230) (lf 8560118002699601379364) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 100615582834835) (lf 83565971046424) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056347) (lf 109963242962996) (lf 2056347) (lf 2056347)) (node (lf 123709958095056) (lf 1098986071620747332) (lf 123709958095056) (lf 123709958095056)) (node (lf 3162407) (lf 8781713156148537688168) (lf 3162407) (lf 3162407))) (node (node (lf 103914386137229) (lf 85764994301980) (lf 103914386137229) (lf 103914386137229)) (node (lf 963880284776317062) (lf 9298167937122211463254) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911015) (lf 936838891573641224) (lf 16040911015) (lf 16040911015)) (lf 3391835))) (node (node (node (lf 13355786375) (lf 900827138461597726) (lf 13355786375) (lf 13355786375)) (node (lf 25841409253391) (lf 9371900839435329765406) (lf 25841409253391) (lf 25841409253391)) (node (lf 7852433429) (lf 1071941933398343700) (lf 7852433429) (lf 7852433429)) (node (lf 2023543) (lf 1062939679260966944) (lf 2023543) (lf 2023543))) (node (node (lf 82814444134824463330082835) (lf 1144026468625399884) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802102669491) (lf 1008906378532012076) (lf 135802102669491) (lf 135802102669491)) (node (lf 1663131) (lf 1130537657895387172) (lf 1663131) (lf 1663131)) (node (lf 3219847) (lf 8781713118765142343716) (lf 3219847) (lf 3219847))) (node (node (lf 7896026205551489900690) (lf 918817891967942680) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4228309023) (lf 139650057355316) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 129756331991148) (lf 1925351) (lf 1925351)) (lf 3506479)) (node (node (lf 999903581552459918) (lf 819740897712652316) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 128106595147973) (lf 85221278220296) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 936856483759947784) (lf 15906726091) (lf 15906726091)) (lf 3260777)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 7822338307344378200092) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1679437) (lf 1130537656016338952) (lf 1679437) (lf 1679437)) (node (lf 909419) (lf 1107962482066194444) (lf 909419) (lf 909419))) (node (node (lf 110511187370117) (lf 139651063988264) (lf 110511187370117) (lf 110511187370117)) (node (lf 29140480991253) (lf 918833285130780712) (lf 29140480991253) (lf 29140480991253)) (node (lf 118211661586583) (lf 1130537656955863062) (lf 118211661586583) (lf 118211661586583)) (node (lf 1024123) (lf 1107993268392067104) (lf 1024123) (lf 1024123))) (node (node (lf 117110136283283) (lf 17046683715) (lf 117110136283283) (lf 117110136283283)) (node (lf 1405154423445192728) (lf 12080021550) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 16980353229) (lf 1107976778201088038) (lf 16980353229) (lf 16980353229)) (node (lf 3195149) (lf 1044949475108126776) (lf 3195149) (lf 3195149))) (node (node (lf 2214797321) (lf 7896125281440327368728) (lf 2214797321) (lf 2214797321)) (node (lf 680003) (lf 9298113886230101524552) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 1108015261108060268) (lf 6778560549) (lf 6778560549)) (lf 3260741))) (node (node (node (lf 2483200005) (lf 107212584615960) (lf 2483200005) (lf 2483200005)) (node (lf 126456052375714) (lf 9372080982320913285148) (lf 126456052375714) (lf 126456052375714)) (node (lf 8707854109071898132676) (lf 1153059502712422412) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 202317522370664) (lf 828743699054985236) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 9887797121270128132100) (lf 109964249595950) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702322573461) (lf 954875276826345512) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510256153) (lf 130852286480416) (lf 6510256153) (lf 6510256153)) (node (lf 9335178535360133824700) (lf 1108016358136594464) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7822230220957885309060) (lf 711652306692849688) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564861) (lf 1135024762163740718) (lf 1564861) (lf 1564861)) (node (lf 15101321375) (lf 1130538758749208632) (lf 15101321375) (lf 15101321375)) (node (lf 3359007) (lf 1044949476047650886) (lf 3359007) (lf 3359007))) (node (node (lf 221203) (lf 9372080980121890029592) (lf 221203) (lf 221203)) (node (lf 125908377247941) (lf 9371954907919625748556) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986864231) (lf 675614713043927048) (lf 7986864231) (lf 7986864231)) (lf 3490127))) (node (node (node (lf 1543577607) (lf 10940022812) (lf 1543577607) (lf 1543577607)) (node (lf 3154468875) (lf 98966650126366) (lf 3154468875) (lf 3154468875)) (node (lf 15101206729) (lf 747682760227078164) (lf 15101206729) (lf 15101206729)) (node (lf 139104664576213) (lf 1071939182068498454) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1171597) (lf 954873085252239432) (lf 1171597) (lf 1171597)) (node (lf 65424767508519) (lf 112155286683692) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810643) (lf 891802896575283236) (lf 1810643) (lf 1810643)) (node (lf 8658083965) (lf 9445561718239270469668) (lf 8658083965) (lf 8658083965))) (node (node (lf 118208171548823) (lf 83565971079192) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107765) (lf 112162266251316) (lf 8389107765) (lf 8389107765)) (node (lf 140752589652176) (lf 1153059506470518852) (lf 140752589652176) (lf 140752589652176)) (node (lf 3309863) (lf 9445804952201567518828) (lf 3309863) (lf 3309863))) (node (node (lf 990895282651873428) (lf 1008892084880736284) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1646665) (lf 138553498501216) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 9445471630853560107016) (lf 1908841) (lf 1908841)) (lf 3318163))) (node (node (node (lf 11208417415) (lf 10940039198) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594852390) (lf 9298167906335885885470) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 134705007206597) (lf 1107970730417373204) (lf 134705007206597) (lf 134705007206597)) (node (lf 13798732086116386390102) (lf 828753594659684384) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 14161207443) (lf 14228676692) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 954873077803057196) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321741) (lf 828753601303609382) (lf 6510321741) (lf 6510321741)) (node (lf 3318163) (lf 9076870031144286797860) (lf 3318163) (lf 3318163))) (node (node (lf 1253401) (lf 1143997876691910680) (lf 1253401) (lf 1253401)) (node (lf 8523341855) (lf 8265060179407863906358) (lf 8523341855) (lf 8523341855)) (node (lf 1990891) (lf 138005219770486) (lf 1990891) (lf 1990891)) (lf 3424567)) (node (node (lf 53328528793625) (lf 1008892084880785436) (lf 53328528793625) (lf 53328528793625)) (node (lf 128106595147913) (lf 1130494775062216712) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 8560181037701221892104) (lf 1941613) (lf 1941613)) (lf 3375473)))) (node (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (node (lf 125355399856260) (lf 9298077833243826683932) (lf 125355399856260) (lf 125355399856260)) (node (lf 12249124496039062568972) (lf 1153059502443986952) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449960495) (lf 1044949472155336716) (lf 7449960495) (lf 7449960495))) (node (node (lf 1006739467) (lf 112161125400620) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864357) (lf 900819985864507432) (lf 64325255864357) (lf 64325255864357)) (node (lf 999917328870719638) (lf 90168208162848) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056435) (lf 1107994367903711264) (lf 2056435) (lf 2056435))) (node (node (lf 99516071190661) (lf 1144052856904466556) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416639129) (lf 1008906378532012078) (lf 12416639129) (lf 12416639129)) (node (lf 6510338135) (lf 1130511270958104632) (lf 6510338135) (lf 6510338135)) (node (lf 3178773) (lf 9445777902016500924472) (lf 3178773) (lf 3178773))) (node (node (lf 101715094462613) (lf 7896161310237346398232) (lf 101715094462613) (lf 101715094462613)) (node (lf 1728707) (lf 9298167929425630068808) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 1099009161364930670) (lf 15638241445) (lf 15638241445)) (lf 3211591))) (node (node (node (lf 10000343173) (lf 10201096216) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174565) (lf 10603528222) (lf 31338833174565) (lf 31338833174565)) (node (lf 8707854107422429315212) (lf 828747553117241358) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1990771) (lf 1098959680723746836) (lf 1990771) (lf 1990771))) (node (node (lf 13758472325) (lf 138546787147822) (lf 13758472325) (lf 13758472325)) (node (lf 134702591025317) (lf 14227767336) (lf 134702591025317) (lf 134702591025317)) (node (lf 12691792315561036808216) (lf 135248185573408) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 115457138711704186634616894) (lf 1153056753127964704) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 47832447000599) (lf 7526983234382605828120) (lf 47832447000599) (lf 47832447000599)) (node (lf 2056381) (lf 1144037459110920238) (lf 2056381) (lf 2056381)) (node (lf 1843297) (lf 1130512371275055172) (lf 1843297) (lf 1843297)) (node (lf 3490079) (lf 9076870049835984470086) (lf 3490079) (lf 3490079))) (node (node (lf 1269899) (lf 6641539521041959993372) (lf 1269899) (lf 1269899)) (node (lf 8412634141899923931268) (lf 117661971955796) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798631) (lf 828737101985218568) (lf 7986798631) (lf 7986798631)) (lf 3424599))) (node (node (node (lf 2617368583) (lf 1134992876326379548) (lf 2617368583) (lf 2617368583)) (node (lf 33538124849165) (lf 8265042151815214858270) (lf 33538124849165) (lf 33538124849165)) (node (lf 5704933395) (lf 1130511268542185492) (lf 5704933395) (lf 5704933395)) (node (lf 139104664330421) (lf 8707601875600417259542) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1155209) (lf 13423370312) (lf 1155209) (lf 1155209)) (node (lf 65424633159703) (lf 376876) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827027) (lf 1044925283906158628) (lf 1827027) (lf 1827027)) (node (lf 141304359002337) (lf 1044949473765949476) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 100615985488019) (lf 918817891967926296) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548469) (lf 9298113875234985246772) (lf 1548469) (lf 1548469)) (node (lf 942183) (lf 1062958374113345606) (lf 942183) (lf 942183)) (node (lf 3440941) (lf 9445840982098098176110) (lf 3440941) (lf 3440941))) (node (node (lf 18144022421519) (lf 85764994334748) (lf 18144022421519) (lf 18144022421519)) (node (lf 7047028807) (lf 129752774959212) (lf 7047028807) (lf 7047028807)) (node (lf 15638249700) (lf 8707610875103090622472) (lf 15638249700) (lf 15638249700)) (lf 3490145))) (node (node (node (lf 1122313) (lf 10939105320) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 9372080983420424912926) (lf 1466419) (lf 1466419)) (node (lf 990909030104334484) (lf 738675561106538518) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13798732086115580952630) (lf 1071947978161569824) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 29139004497941) (lf 1135024762163740739) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642742935) (lf 13690830892) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389369941) (lf 891803996086911014) (lf 8389369941) (lf 8389369941)) (node (lf 3449251) (lf 8707691956389057855526) (lf 3449251) (lf 3449251))) (node (node (lf 1677910037) (lf 98966247473176) (lf 1677910037) (lf 1677910037)) (node (lf 12819292319) (lf 8265105215404137693238) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 1071984265065775208) (lf 1990819) (lf 1990819)) (lf 3277113)) (node (node (lf 1297089471455658008) (lf 6715425576528734748700) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 128107132035209) (lf 1130511267736879112) (lf 128107132035209) (lf 128107132035209)) (node (lf 8389500973) (lf 1153035862943989768) (lf 8389500973) (lf 8389500973)) (lf 3539313))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3277175) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 9297969746852769595420) (lf 1351843) (lf 1351843)) (node (lf 1044949476249747592) (lf 1044920334828765192) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1135037413930598604) (lf 9076861008551869251592) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9740205152083657170950) (lf 109964249595944) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12148170899) (lf 123151745122344) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 891797948437413910) (lf 1761367) (lf 1761367)) (node (lf 140204310192311) (lf 1107986671322202144) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 83418980840614172431630340) (lf 1135030262339436640) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653868811560468630) (lf 15033172012) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 1130531060959739942) (lf 15101305045) (lf 15101305045)) (node (lf 3178761) (lf 8707908129171172032550) (lf 3178761) (lf 3178761))) (node (node (lf 3825410071) (lf 100065759117336) (lf 3825410071) (lf 3825410071)) (node (lf 1548473) (lf 9371954895824997842998) (lf 1548473) (lf 1548473)) (node (lf 7047258181) (lf 1130538761970434152) (lf 7047258181) (lf 7047258181)) (lf 3473723))) (node (node (node (lf 872488965) (lf 3441023) (lf 872488965) (lf 872488965)) (node (lf 25841275035655) (lf 9298122869240100470812) (lf 25841275035655) (lf 25841275035655)) (node (lf 130305886871749) (lf 114359612309516) (lf 130305886871749) (lf 130305886871749)) (node (lf 17047609578) (lf 1107963581577822222) (lf 17047609578) (lf 17047609578))) (node (node (lf 13624270987) (lf 123156241842220) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 918844280247222312) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510272597) (lf 138001863180320) (lf 6510272597) (lf 6510272597)) (node (lf 114852675792889672658288700) (lf 140751448047648) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 117110136348821) (lf 6641530511643681980440) (lf 117110136348821) (lf 117110136348821)) (node (lf 499739) (lf 1008918473160097838) (lf 499739) (lf 499739)) (node (lf 8523604055) (lf 1130531062167699512) (lf 8523604055) (lf 8523604055)) (node (lf 3326231) (lf 936857587298123844) (lf 3326231) (lf 3326231))) (node (node (lf 101165338640532) (lf 9298122867041077215256) (lf 101165338640532) (lf 101165338640532)) (node (lf 97926090784102505085681668) (lf 116561923440716) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547813) (lf 1153059509289091182) (lf 16443547813) (lf 16443547813)) (lf 3391821))) (node (node (node (lf 13221601413) (lf 89620667007004) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 1134993975837818910) (lf 57727112241161) (lf 57727112241161)) (node (lf 1504262753647902734) (lf 1062934733740933134) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 16577880243) (lf 1071971070456479764) (lf 16577880243) (lf 16577880243))) (node (node (lf 25840603750411) (lf 900819991971561526) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002857885867424759956) (lf 15033172008) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761931) (lf 747687708499165220) (lf 761931) (lf 761931)) (node (lf 140204310388927) (lf 8781397866791225835556) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 84023517546404981246148614) (lf 9297870665461944008728) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1466539) (lf 8264961099116549947444) (lf 1466539) (lf 1466539)) (node (lf 12987084341976450695200) (lf 1130533261996294212) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3260709) (lf 1153051260938616940) (lf 3260709) (lf 3260709))) (node (node (lf 85837127663781805736280084) (lf 9297870667660967264284) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821732469624815622) (lf 139652204838996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 1107960283042938888) (lf 15638257831) (lf 15638257831)) (lf 3293529))) (node (node (node (lf 9597689991) (lf 89620801224734) (lf 9597689991) (lf 9597689991)) (node (lf 11068532865973856059404) (lf 9371864810638310735902) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5704933445) (lf 1130531059751780372) (lf 5704933445) (lf 5704933445)) (node (lf 1103514964915290292) (lf 828752495148040224) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1543675923) (lf 1135019267223158860) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 1008905279020367916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056403) (lf 1071946881670430756) (lf 2056403) (lf 2056403)) (node (lf 3162371) (lf 1153035864823037988) (lf 3162371) (lf 3162371))) (node (node (lf 118209782145159) (lf 1134990677302935576) (lf 118209782145159) (lf 118209782145159)) (node (lf 16980091037) (lf 9298167918430513791028) (lf 16980091037) (lf 16980091037)) (node (lf 1990885) (lf 1153059506604736582) (lf 1990885) (lf 1990885)) (lf 3408175)) (node (node (lf 855771350710796430) (lf 1008892084880769052) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57729259970569) (lf 1130484879457419272) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 8707691939896383438856) (lf 1925227) (lf 1925227)) (lf 3342691)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 100066027552796) (lf 1351717) (lf 1351717)) (node (lf 15772262603) (lf 1071941932593037320) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413930598604) (lf 8559955859918876213260) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 110511187370119) (lf 138549404860456) (lf 110511187370119) (lf 110511187370119)) (node (lf 1482805) (lf 138546786975784) (lf 1482805) (lf 1482805)) (node (lf 7986667543) (lf 1130533258909286422) (lf 7986667543) (lf 7986667543)) (node (lf 1112522164304265398) (lf 1044942872669356064) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 117108257235091) (lf 16912449603) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772715033) (lf 17046683692) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832804045) (lf 1130534359494672422) (lf 14832804045) (lf 14832804045)) (node (lf 3293449) (lf 9445795906519405789222) (lf 3293449) (lf 3293449))) (node (node (lf 1677893641) (lf 7822320290746845429784) (lf 1677893641) (lf 1677893641)) (node (lf 565315) (lf 112163608428616) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 1099008061853302892) (lf 7315693605) (lf 7315693605)) (lf 3547567))) (node (node (node (lf 1409392645) (lf 702645109250031640) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 9371954881531346681884) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724033677) (lf 1062934733606715404) (lf 114912724033677) (lf 114912724033677)) (node (lf 8657952873) (lf 8781695092272004923406) (lf 8657952873) (lf 8657952873))) (node (node (lf 24740957888517) (lf 138551552344108) (lf 24740957888517) (lf 24740957888517)) (node (lf 101716973740181) (lf 13422362664) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510272537) (lf 127553751547936) (lf 6510272537) (lf 6510272537)) (node (lf 9445872513900345131196) (lf 1099008059235991584) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7822230220957885309074) (lf 85772107743256) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 516123) (lf 1135023662652096558) (lf 516123) (lf 516123)) (node (lf 8523603999) (lf 1071957876786708536) (lf 8523603999) (lf 8523603999)) (node (lf 3473693) (lf 8707908145663846449220) (lf 3473693) (lf 3473693))) (node (node (lf 1269787) (lf 9371954879332323426328) (lf 1269787) (lf 1269787)) (node (lf 125907840344261) (lf 9371909871923351961676) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986815079) (lf 5534689829625983565832) (lf 7986815079) (lf 7986815079)) (lf 3359055))) (node (node (node (lf 7231862348606289805445) (lf 954848888547205148) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57728185999369) (lf 1144001175226794014) (lf 57728185999369) (lf 57728185999369)) (node (lf 123709085556937) (lf 85222083526676) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724936101522781667380) (lf 747680004065984534) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 10671480971) (lf 1144014371850010678) (lf 10671480971) (lf 10671480971)) (node (lf 31339772796967) (lf 17046683688) (lf 31339772796967) (lf 31339772796967)) (node (lf 614427) (lf 1130504672546062372) (lf 614427) (lf 614427)) (node (lf 9445881521099197104318) (lf 8707691955289546227748) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 118207768879251) (lf 900803493189976088) (lf 118207768879251) (lf 118207768879251)) (node (lf 9224227824150015983770) (lf 9298059832039456702516) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 140752589668572) (lf 1130537660042870852) (lf 140752589668572) (lf 140752589668572)) (node (lf 3211559) (lf 9076861061328427384936) (lf 3211559) (lf 3211559))) (node (node (lf 121506572181645) (lf 810733698323644444) (lf 121506572181645) (lf 121506572181645)) (node (lf 1035937878814244998) (lf 9371954913417183887446) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781959) (lf 8560027915313891016712) (lf 16577781959) (lf 16577781959)) (lf 3473755))) (node (node (node (lf 10134610055) (lf 963857187447529502) (lf 10134610055) (lf 10134610055)) (node (lf 34637770711055) (lf 8265105202209998159902) (lf 34637770711055) (lf 34637770711055)) (node (lf 64327135043605) (lf 1130534358286712852) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975260759) (lf 1071946878649925664) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10134659219) (lf 963886874261880867) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 12214255660) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956932425629850) (lf 1107975678689460260) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3260675) (lf 9003074047650059616292) (lf 3260675) (lf 3260675))) (node (node (lf 7896026202252887867526) (lf 963853888912736280) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8523341879) (lf 7896107283534492270646) (lf 8523341879) (lf 8523341879)) (node (lf 1990887) (lf 138004548681836) (lf 1990887) (lf 1990887)) (lf 3522863)) (node (node (lf 8191210140077751713934) (lf 900805692213280796) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 110514274869385) (lf 738675560167014408) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726059) (lf 8560172030501967134728) (lf 15906726059) (lf 15906726059)) (lf 3309929)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 125906229436549) (lf 7896125283639350624284) (lf 125906229436549) (lf 125906229436549)) (node (lf 59928551661581) (lf 1107970729612066824) (lf 59928551661581) (lf 59928551661581)) (node (lf 1040495) (lf 6125057699778824273932) (lf 1040495) (lf 1040495))) (node (node (lf 13490135177) (lf 107214463729708) (lf 13490135177) (lf 13490135177)) (node (lf 64324987412517) (lf 954862082686615592) (lf 64324987412517) (lf 64324987412517)) (node (lf 122609976533143) (lf 1107970730551590934) (lf 122609976533143) (lf 122609976533143)) (node (lf 1040507) (lf 1153029265336860704) (lf 1040507) (lf 1040507))) (node (node (lf 86321931657349) (lf 17047249022) (lf 86321931657349) (lf 86321931657349)) (node (lf 1405154423310975000) (lf 1144013269854748718) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14832738461) (lf 1153012774474874918) (lf 14832738461) (lf 14832738461)) (node (lf 3162383) (lf 1062963873617641528) (lf 3162383) (lf 3162383))) (node (node (lf 3825475609) (lf 112160387203096) (lf 3825475609) (lf 3825475609)) (node (lf 1614019) (lf 9371900862525073948744) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 1108015258960576620) (lf 15906709733) (lf 15906709733)) (lf 3293509))) (node (node (node (lf 4630683653) (lf 900827138058944536) (lf 4630683653) (lf 4630683653)) (node (lf 126455045701766) (lf 86864371712030) (lf 126455045701766) (lf 126455045701766)) (node (lf 8117504253868195217548) (lf 698139315632504846) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 202318730346604) (lf 882786895388737556) (lf 202318730346604) (lf 202318730346604))) (node (node (lf 10537246859) (lf 123156241842222) (lf 10537246859) (lf 10537246859)) (node (lf 103916265447589) (lf 1008918473160097832) (lf 103916265447589) (lf 103916265447589)) (node (lf 5704851481) (lf 138004682096672) (lf 5704851481) (lf 5704851481)) (node (lf 2089087) (lf 1153052355081388064) (lf 2089087) (lf 2089087))) (node (node (lf 1237015) (lf 711652306961285144) (lf 1237015) (lf 1237015)) (node (lf 1548467) (lf 1144031961552699438) (lf 1548467) (lf 1548467)) (node (lf 17114587351) (lf 1153022670079524920) (lf 17114587351) (lf 17114587351)) (node (lf 3408159) (lf 1062963874557165638) (lf 3408159) (lf 3408159))) (node (node (lf 1286299) (lf 711654505716105244) (lf 1286299) (lf 1286299)) (node (lf 117111747289221) (lf 138552156323916) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927751) (lf 8781325793804024987656) (lf 7449927751) (lf 7449927751)) (lf 3539279))) (node (node (node (lf 2617319431) (lf 10469531676) (lf 2617319431) (lf 2617319431)) (node (lf 7181033515) (lf 9297969747952281223198) (lf 7181033515) (lf 7181033515)) (node (lf 123159329734856) (lf 828747553519894548) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104664576181) (lf 1107967979624333334) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1171593) (lf 963880284506996808) (lf 1171593) (lf 1171593)) (node (lf 65424767508503) (lf 116553870065708) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810635) (lf 1130512369127571492) (lf 1810635) (lf 1810635)) (node (lf 70927023841377) (lf 936856485638996004) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 100615582834823) (lf 810731499300421656) (lf 100615582834823) (lf 100615582834823)) (node (lf 4094009373) (lf 9298077846437966217268) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 138002669551686) (lf 843877) (lf 843877)) (node (lf 3326247) (lf 9076897092324469669996) (lf 3326247) (lf 3326247))) (node (node (lf 990895282651873420) (lf 10469310492) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4899528773) (lf 139653010145376) (lf 4899528773) (lf 4899528773)) (node (lf 7047028777) (lf 6789149491433807593480) (lf 7047028777) (lf 7047028777)) (lf 3375457))) (node (node (node (lf 13355901063) (lf 10603749406) (lf 13355901063) (lf 13355901063)) (node (lf 11142328842320922066958) (lf 9371954882630858309662) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 121510330671253) (lf 1153059503249293332) (lf 121510330671253) (lf 121510330671253)) (node (lf 13798732086116386390070) (lf 114360349671456) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 7748434236364146507923) (lf 1135023662652096579) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 13422362668) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389402717) (lf 1130504672680280102) (lf 8389402717) (lf 8389402717)) (node (lf 3326211) (lf 9445804912619148918820) (lf 3326211) (lf 3326211))) (node (node (lf 18143619768341) (lf 7379508360984463310872) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564855) (lf 112162400469046) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 140754334384256) (lf 1925315) (lf 1925315)) (lf 3473719)) (node (node (lf 53328528777241) (lf 10469359644) (lf 53328528777241) (lf 53328528777241)) (node (lf 128107132035269) (lf 828747552714588168) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742765) (lf 1044949471886901256) (lf 7315742765) (lf 7315742765)) (lf 3408241)))) (node (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 1026919682161262724) (lf 116558702215196) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12249124504285601153036) (lf 698139315498287116) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8523735087) (lf 1062963870664851468) (lf 8523735087) (lf 8523735087))) (node (node (lf 9597722763) (lf 112163272884268) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864341) (lf 1008906378532012072) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951382) (lf 137999715434528) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056427) (lf 127557308317728) (lf 2056427) (lf 2056427))) (node (node (lf 117108257235077) (lf 5829873772398985314328) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416622745) (lf 12214255662) (lf 12416622745) (lf 12416622745)) (node (lf 794719) (lf 1130512370469748792) (lf 794719) (lf 794719)) (node (lf 3195157) (lf 9003074058645175894072) (lf 3195157) (lf 3195157))) (node (node (lf 101715094462601) (lf 116558433779736) (lf 101715094462601) (lf 101715094462601)) (node (lf 1613893) (lf 9371954905720602493000) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 1130537662861443182) (lf 16443613413) (lf 16443613413)) (lf 3260743))) (node (node (node (lf 11074084997) (lf 13087473688) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 1134993975837786142) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898083468) (lf 882790748645785614) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986913395) (lf 1107966880112705556) (lf 7986913395) (lf 7986913395))) (node (node (lf 13758603405) (lf 139648916504622) (lf 13758603405) (lf 13758603405)) (node (lf 134702591025301) (lf 1135023662652096552) (lf 134702591025301) (lf 134702591025301)) (node (lf 1549285556453179416) (lf 138005219033120) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 115457138711704186097745982) (lf 6789149506826970382372) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 30238650327059) (lf 7822131139562495524888) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564851) (lf 16912449582) (lf 1564851) (lf 1564851)) (node (lf 8657838175) (lf 138002669535300) (lf 8657838175) (lf 8657838175)) (node (lf 3522847) (lf 1062977069367787624) (lf 3522847) (lf 3522847))) (node (node (lf 1286173) (lf 7822131141761518780444) (lf 1286173) (lf 1286173)) (node (lf 8412670170696942895236) (lf 9298122900026426048596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6912794663) (lf 882780298318970888) (lf 6912794663) (lf 6912794663)) (lf 3473751))) (node (node (node (lf 4764852231) (lf 1144000075715338268) (lf 4764852231) (lf 4764852231)) (node (lf 59926403915789) (lf 109961766567966) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430150867) (lf 1130512368053829652) (lf 14430150867) (lf 14430150867)) (node (lf 134705544077493) (lf 8707610882799672016918) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14026907785) (lf 954875276826345539) (lf 14026907785) (lf 14026907785)) (node (lf 93694038668630720082395158) (lf 138546786975788) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827019) (lf 1130531060825522212) (lf 1827019) (lf 1827019)) (node (lf 17249067261) (lf 1062963872275464228) (lf 17249067261) (lf 17249067261))) (node (node (lf 118208171532435) (lf 954846689523761176) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548445) (lf 8265105214304626065460) (lf 1548445) (lf 1548445)) (node (lf 843843) (lf 1130533262130511942) (lf 843843) (lf 843843)) (lf 3457325)) (node (node (lf 34636696838159) (lf 810733698323677212) (lf 34636696838159) (lf 34636696838159)) (node (lf 4899528713) (lf 698134917183275016) (lf 4899528713) (lf 4899528713)) (node (lf 128108541542600) (lf 8781397851398063046664) (lf 128108541542600) (lf 128108541542600)) (lf 3514795))) (node (node (node (lf 9740061028098481635332) (lf 13086588968) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3691421747) (lf 98959536521256) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364884) (lf 747682760361295894) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310421719) (lf 1107976775717404704) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 46731190542357) (lf 1144031961552699427) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968320663) (lf 963886874261880876) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820701) (lf 1130512369261789222) (lf 6241820701) (lf 6241820701)) (node (lf 3482023) (lf 9445561719338782097446) (lf 3482023) (lf 3482023))) (node (node (lf 18143619768329) (lf 9297969744653746339864) (lf 18143619768329) (lf 18143619768329)) (node (lf 17114325175) (lf 117659958689846) (lf 17114325175) (lf 17114325175)) (node (lf 8929278100447367282850) (lf 1130534363923857512) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309881)) (node (node (lf 303139) (lf 7379508363183486566428) (lf 303139) (lf 303139)) (node (lf 1044949476249747652) (lf 891797947497889800) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315497005) (lf 8707908112678497615880) (lf 7315497005) (lf 7315497005)) (lf 3277173))))))
set_option maxRecDepth 524288 in
private def p28843 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x42ba858c0751d8201dc76c85bf00d237341ef839100de38a40b18051070239a40ca90af810e1c443c687a3078e11042458ee11dca3e562e48f950d2542b617b8ee4a157021c854c1951cd1429e10085b30ac1429630485750cc1128e1c7859108d20eaa250c4a109ba128a851c0791f9d428622f849ea13f190c2d2857ea13b11ac1d55085a12642140a3476f872e1dba84dc055028e000c042509982fe39a284bc2dd0ea1425601580271c3105161c883c7028a4216842879ea12716ec24883c6a12341cc02c908f8fde0214846c7d50e1d422e2e7806d07a1421e02d81dd028900d60ff80348ea308048434719819a1d444028718a11300240b550878b66018411743cb87320f2a842c7f30e490b2e03983ce85930b2c19b82c8a107141c840c5310a993ece03c8fb2a0ff055429c849ea0fb113c3324ebb87ee38d62cd85da82e306640c78e3482db05c400a816c9c833aec73982a11c8141ee1038045043141e6077812a8cd7192c50f46658a0e1532308c66b0ace1992306c6110aca183283bc81b0ebf1fec3af507583a603bc7bf47638f1e1d8a839c5b10bb141c61298278844316a4110481584f2205440b876685e3190c2d2866285db0bc4176834e9ed71a5c30b8f6aa0df03bc0b5506d8b4210cc3084f179e2a3c643158f169eef09e434b8f7684271e343f8403183fe00c412f8212a0d303bc09846918c86199a346c68d0ade1a42821c3332086204a07ac1b901ea13ba2aac11320d1154e2aa84d30aa520b6416878b86661e3c3c54775901a1dd2361c5c90d861a2a835c3970b4a0f0428984791ebd41a62898f5ea0cf1a2c34482ff0939075e0db81d6a0cb14d42a6506385aa08ba830c0170afd417e2e68624a0bb0e4403283c68e8f1d1c3ffc7f30ffd416e142834ea0b3012c0965057845e41563148706a0a7020c3a2c74520a32044384504f8c521fa2826c08320971e6c4078706a09334cc14d8c72a08f1a547b550458b821772821c8230f0141061c783a8a07f203c3cd503d83e624e281dc4db09da10da54ec2d5153940e60ff82128d4b1a54352503785620d3a01ac29b0b1200d410a50358b0e0f8c2ec503386261d344078778a0631974358502f81de04b2816c53b07021b3a7bcc37d1ef140ae34d85370d0e1b32814c1b306da04e40f0502783660dc406581e28cab196432a857ea0470d6430086a883d706e40f544238a66408a20ec41d098e108a812c5010bf63daa811c69b0dc240861bd86cea03f1bf439c501d8daa2f5a359c5150d653d2e36c86171e9504d634c86b10d66190c2cf857e825f04bc0068134a037081c01f85a7057a087a376c04b07751bae00386ed0dd5405e03b9016a033151c35f8fa78e621f5a002c00500023e9a80bc3990932173c1e950158b360ee2809c7c50e1940462c48212a01f08241798238a01b0dfc7d1480388e611d4277477d8412171c11b46f188ca0efa374c7790efa1ba437888030fda402e33d85590bb14026287843aa00f0a141815005809604c2801c04b08f204c23bdcfe90ef5400640787e89fff03bc0b746d18d361b427fec7f30ef93fee1cb8207009a008a7fcc45f09dd3fde23284be9feb0fb47f04ff38b4210c41e04fef9fde17627f8c8110e3d1bd637a88009fdf3fa43f54fed8b5201341de4feb8faa1e5a7f4c8110e893f9e24384be9fcb190c3474fe387e23f862e28fd69fbf11ac4c7474b81e20d3a37cc6f90e9502a60de80a89f4f12fc7d383aa8f8b1fcc3e24fdd87320f327ebc399079d3f3e1cc8fd68e6b3f3c39a4445888a3dd637f873a8f673dd43d94fdb9f7a204a7ecc69b047617342e886d09faf174c1e74fd58ba208e27e9c0ef02d13f46227854c8f5f1ebc7e7c8230fad3f3609281130045047e087811f00453f2e2ba866283ab144c0ea4fc98a1e11f27e3c39907a51ef63de85469f8b0e642e983d29f6306dc7d84fc38bea098a7e0c45f09053ebe0db8fae9f7f1d647dec8230f5d3eee3ca87218fe61c827dcc6430cc13ede34c86b29f6b20443c94fb38ba608e237fc6ff0f651d6e40b875a8f7b3da43ec46fd8dfa1ef27cec1b71f393ec628b8faf86be075a7d6c7970faa1d227d5c51508793ea625f8fa78f2620443e14fa58ee220343964f9d8a323e727d1c69b0d953e862ec8f9f8f2620443f54f9d86ce075a7cdc5eb0c113e6641086369f2f1dc440688188bcb172431045e38bc6158c2f24f958aea18827c9c5630aca18827c8c70110391bee40a85fd0df61fdc31d46bb8c2e1aec31c88219042208c3fa47f98dfe1fe27c2c3571f093e3e39888128d771a5c29586170d753e36105820d069d3df634a8f7c8e57205c39540f581ea07aa7c5c39b073a13ba7c4c0f90c9211fa7c3c5fd04cd3e1628285fd0d513e0e0d88505038d3e061b181191ebd3dfe0eb81d306c604c27bec5050d4d3dee09081ac9ef306e40a981ea8edf16941df4629901e1d32313c6270ada18a2381c7030edd1f8637487e10ac13dde7b986be9eeb1fec4144f7390521dae3fd876a8ecb208c3b24f7181de008a7b7c1b903d93db622f847e9ed718dc35487f71ed3205c40a4f6790461cd27b2c82b0e7b1f7c39e473190462082382c82110521c1437f88130f661aa426384488e031c043984f638a3e151a0eac1b7023607527b0c5750ada06e40f5815502a61a3a7afc1b703a9) (q (ReplayFast.packedGroup 6 0x43ce77090f18bba43be2b28624a1d700dc23580e70756051c3c88723901e1c8a17cc2d3045d0ae61cb804705f10abe15c82af069d1876861861d0113080404450e985aa0b4c8748ee4a1cf191c1a750c98bba178c2cd8400a16f15c42b980228c3b42dc3d042f988660ef20e6cedd039a160486590c91dca0be430e8ec104863b2c02b8ed92186122c3cd880f0f820e2c7348ee7032a43962a284c0a1a30e1c1a750cd814a0962864c5812189187617c85810412171c11c85e1059a4324772861d1d96403c72d90cd1dae16343488edea19b0fb42dd8ed8a193171c10482f904720bd430e8ecaa127109c277480180b2430a17cc2f9219a20042c085dc85f33b7c2c68ed7072e0be42e290e485f33b6417c88018b86432217cc0591dbe162c77184770e221e343d190c31dca190c17c4477a152000217cc55b0aae1c44387878d0faa1e8c3aa83c721a2121c24682f91d81073676e847703991b2e0c2805521cd16ee0c285bb21a511de23b86f51dca336c34885c70b823b0477082431d960e2c1c18e690aa63b9c36585450d722f5a3f1c8110fc6158237ac597218919de37a879688ef424c2e28edf1c6a3b5c01684771dca43ac760805704863b2c33b85dd0b323b8c31f846909461e5c3c987d510222004384865101020a3c0ba83208cef3b942de8201071e0b342ee85650b323b8c31f84a30f2e1f543f288090ac219dc2f486b70c463b82875d0930b8a43b223bce351dae00b48758ec100ae090c76584770f26204438490a9010143ae2e2820921d608e271ac5c507da38d2876c209046d43ae17a82ff1d96396c0cc80552196166c2cc8ed71dc6439e01684a321c7414404050cb8b8a1772849ced91dbe187476590931d82432c2b785630b82170c77085e921523b942df820100b20e44861879d0f36204440787e30e0e1584040863f005a00a47718ed71c86433e23c82bf0ccd432e854805921c6424c76085bf21ce016486583910e221e343d190df219e0f1a873d0a9059a01648698e5b05ee438e77290c30f36203c38390cb810200b48658ed6a1a701641c8848d078e1e6c3cf880f0fe61c1c39290d2a1bf159c2ee509380b20e4410485c7201e08e472d82cd05ea3b9484984910f361e7c40787f30e0e1c940c290d38102000c0a3461d84861df476041cd9dba0734866861ca18f431c77350638402015c044c5bd20c5021e2f5860a8003021c0008088a19b171434850ab85ea08e233cc38f005a0eaa30ec1cd1dba433430e8ec08c7b17ac312461d9db216fc02c83910b2e19e4765861d004a00b401490951dae390c864839708660f04232863d21a642ac1e350d3890e123472d8fff833a3ffa31ec059059a0bdc86b8e5b0eae12340c2878d21cd18762df820100b20e4404187090e221c3c408878d0faa1f8c3d18755078e435c116863d1dca19c42b085e70c3a434a31ec5bf040208b41c8863c8cf33b642df80590722415c72d8679004a00b401490951dae390c864839701de06642e180870e221c3c3c687d50f461d541e390d121ae121c2be82cd0d1a05cc0118381013e42ba33cc5bf040201641c880830e121c4438788110f1a1f543f187a30eaa435c11682d50cf1433676e81cd20d3171c348c5970bb919e6772863d8b8643442ba863d0ac21874214c6251dc10ea632186ad0cc10be634782ff1cb5073676e8edf219a0734760805705f23b2c214870910221e4c3488fe107da3b5c1c7802d07560ea4251846b08ee119420b8ee31c863b9470c82bf05ba010c72d819d20d111de1c78678885317141cc8cdb19b2021c0418185031e009401690951cb6390c76b83ed0b360efc1de83d108be11dc214849709dd1a4602b82010e121c3c40887d50f261d54117855f0b7a3b947f083ed1dae19e601683ab094611ac3488ee3057e390a17cc67900ae0664043870910221e4c38787d50eaa1dfc86f8e5b21c60b54772849905f1438e0cc8057040208bc465831316e216f414783ed1dca1a4476b50df80ae0664043870f0faa1dfc16983148cf3015c0cc80870e1220443c9870f0faa1d543bf82010b8a0b3433c822f0626396c2af85bd051e3b94871869121bd43a624c8e5a839b171410481cd1d96403c72d8239030a0c744a941cd839a3b7a873c7c9097d073610481cd1f650bf6395873685f317141cc83d10d1e0fb43218ed721c23b8a0e6c2090b8a0e6416686791cb60be417e81cd1dae43961f683ce839b066401681cd011241468288792a1c70e641e8867d82b626420e6c19919b633641c7802d07560ea4235808908ca105c721870f1c3203bc3ea80430efe008c18980a1051e0d3c0e681328cf30b340cc8055010e1c3c3ea877f0629157633e855d0cf1438601684a28d2300b41d584a308ca3b8c2cc8690a1bf0fb476b50dd83ba39a2866d0cd1db9436e2208e28a1b3171c2ee50d7840216fc11750d58b8e403a869cee10b82189282bc20103060b4c82b8086a1a30e4410085bf045e0f1c16690cf890e1a3a866d0c90b8601f455784012197166c2ee50c99db2016477290c321571e6c40787072155431e2a28e68a18b170c2ee50c3872216ec24583c6a1830a3c18950bf870242f629d81eaa1771fbc2ec50b9857e04c285bc7d50ea942d60ba81a11c8612340738144a167160c2ec50af8b7e0f7c1c88e2919b239a40f681950a76) (ReplayFast.packedGroup 6 0x1bc439383c9155d1c9e37881cd1d960ae46e68e5b0e4e3b9444685cf0efe0e640cc9003213616b42d98ee11d8208ec3438626a137073441988d71dad400e6e6819922751dfe76582b91b9a073437884871c86449c388870f0f1a1f543aa877f09323b94044900b1d823f5616691028eff1bc42438dcd1d96073472191270e1e1f543aa82b91cb61c9c17c84291dca3b04166820900f23f5215ccdcd0332073437884870baa3b6420383910b6201641e388330f421e6c76b87d5101e1fbc38385d9216602142c08edf05724252378cdcd039a1bc484d877f1dca16bc857819d01de449403b91211ffe3b04166820100ae08bc3ab878d0fe2400a892c1cd0efe3b942ea8ed9080e122c5cc50af8efe3b9484d86f11b9a390c8578ed922423b0402b909b1b9a1dfc7728e43215e3b6403b8399031e07342d7912710661c4476b878d0fe2176485985810b0a3b7c77183d3079a15bc2b685cb1dc218bc77386ad0c0e0eb4330506d839a10cc836860b0d5a17ac858cee70c5e3b82857c0592186412c893477fa1361bc46e682f70efe390c0ce8fff02da014403b807500de42c476c90af1d811dfe378909b05ee37340e6877f1db2173c03b8fe5201e3b8c76085850b66084e02b85d90426449a3bfc18f0052073402c9091224e16148988ee30efe3b0284dce5b1b9a06143788055224a3b0400081cd0b661c44387878d0faa1fc43aa85d9212e1614772909b1dc5449637881cd0baa44a476c8407091a2aaa84dc1cd0efe3b042d987110e1e1e343ea87a30eaa1d441668fe50b9e3b64847c39122491dfe2e882f51fc91bc66e681cd1d960664378839921363b042d980570efe44e477285cf211d44e66e680570332022489c874ca11f07344198ed7211e44ee3f787d50e1e0002847c88d11ad20ce016908f20691dfe6e6909b1d82015c0e685b30de20e6476581991c86449c388870f0f1a1f543f88755206a022476b8ee50b9e1dfc0d688328e4f123c393509b8de201e47e2477f8e1e1f543bf87110f1a1fc40e685d9216616042c28edf1dc6190c84f85eb1dc218bc77386ad0d1e426c33148d7809607342ec90b30b02161476f8ee30c8611e484f83c10c061982378cdcd1d9606640e685d51db2101c02c913b1cb61bc4772912b1d8244c400046f180b207342d881992186122c3d0879b11ae1f5440787ef0e0e1f042ec9035010a12fc2c08ed7004a1bc289dcdcd1db20664246913aa28b440c760472785ae060c805878d0e4d402e2d7900aa28711bc8a0c38f075544fe2c285d8a27b080411742f9840216cc17c50cd8bde433289dc1cd0b620e446e68059078e1e6c89cc80f0e0e000289bc6271dc144d61798075046543ce2e490f2a267082417a85d1046944c610081cd0b621c44387878d0faa1fc43aa822d21663b7c30d8ee1225f172431e512d8f1a1c44000512b80ea430610482ff1fa9426e16690c0a0171fc4405900a9f6707341f482091f664484166912b1cb61e340c287278e221c9c84d512b90161fc40e682cd05ea3b942d7900a88530154893842920ad400e81a85d91dae161477182bf200544861049120a25308247d982f51dca123c56151278052063c0425125891a0f1a891c05722460824760512380ae01547608e5b22430bcc7d9511f814613ba88ec58520e5433e32185a5219d42ae2e890aaa23717b4277421384261c4288cd0510109415e073817d028d3b760d09056839b3b7485a81cca22f0f547eb5115873201dc24c83d0879f0e6403683cea22711e41df5111873201e41e7510f8966267a886c59108de1942819c24305aa40cc044510981ae38a238bc80f0e2d42d61ea85e2a0af00f404c47818a661542365c8230f020cca214c7250fe61c320e6cedd039a10a40368dcd00ee396c2e286cb0bb916ee1219056885307340288edd19b23b6421485bb00d201ac0338e5b1d8238a42df90b51cd207740c090fb8706079c4a250dd81ce05f42358037020d42d686e90b4a193063c23684be8b773b740e685bb00de432471450e59cd24394869c38b1dcd432676c844121f516ee6e68e5b213216ec72d8ec11db216fc6e690d305ba3b942e190c88b77373403a8e5b0852171c76c8017046a0b3417a85bb1dc9437e86f868e885310a404685e288533b2c76c80511b9a10a40cc910d1d82090c884910f1cb50c5e1478316a21f01bc76c85bf1b9a0e4402880010e221c3c3c687d50f461d541e390d7090e0b340b690b1215d44362e390c8a1e718942ba868e88533b64879807500de05640ab8ec11d9637341218e290c3a3b942e1868f0aea1104214510b8aea1892842c49105ae4212879ced900a23b2c6e68e5b22123b040388e290b8e110487946cb8b36166476b86cb1dc5442612185bf20ad441e16990d6a20b1e6c40787c1097d436e0ee8a70839b07346e68edd21b60e642e283f5079d440e1048fb2890b066c04c44818902135424247c788d600dc25f87c30f8e20443ea879310120eac2ac867a8c3b019430e510189a6126a87fce4321fb062c73450ad830239a225ec487091642b40b74105891a0e4403183c70f36203c3e0879d10221c7c0d090b51c8639a4073803708d604140f984bca1b73b740e68dcd1db2436c87dcee10b8243c2363c59920891b1636386c503d943e61cb83bea1ef065c73450db81ae436a87ac51303a5))) (q (q (ReplayFast.packedGroup 6 0x43fc00182ff1cb60734059817519b200f407781050b0216142c185871dc63b7c76b8479072e04b41e08ff308663dfa082c2ff1cb603bc001803d00d2073476c83dd020a02cc0ba85b107221754117824501323b2c1ff84bd078e1e6c40787c1000605d473480dd0752119425d854521a50ea61cb80ef000600f40e68cd9025a41d47f98edf0c62434a117c5b1045e400483942ffa15a02ca17cc7df0f110416760800300d6041476c42d7851e04c20a4c78d0ead02ce05981cd1db216c41c8800307ba0bfc0d0819b1d96396c24683c70f421f543aa81491d82091417c4149800601ac10486f10006073476c83dd01660bfc0cd8e5b091a16c41c883c70f3e1fcc3928e6903423b2c77282d70292077488442ff839a3b641ee80b30baa0bfc4c883ff07520efc1d4883f039a0f74001803d0b620e4466c806901de12f41e3879b101e1f0425f8465205e037483a8ff30a2e146476f8997093317ec4d843a9907620fc0e683dd1d96091430e8ee507521fa4407874d05f21b1472d43a9839a0f742d89073223a42cc46b85811dc63b7c2e48479075242c2117c20107221d343cd822f078e0b34243816e85ff3b640018ec100d6082417f8e5b091a269437884a085ff073476c83dd00063b0403580b3007a336407782ff0f36203c3e090c11dca037424589a5097e11948178f7f09aa440217fc00300d607341ee85b107220f1c86184871dca0bfc0b7447780d602621dfc0031cb6336406b8e691c52077487d41ed870607b211cc2e9069d041606b84988167073476c83dd08ee390c2d88391000602cc0cf8e5b020a123476b83c7072e01043cd880f0f8212fc232846d1dc616941df40b3839a3b641ee82391d8211dc72185b1072217544c883ff0166396c24683c70f36203c3e090e4816702cc77282f70efd02ce0018041107e07341ee848b21861e743cd8811101e1c543e084bf08ca11b477185a507821054059480b8bae254a3f8c6d913651dfe4a98987044a25c211cc4771c86073476c800300d60ae477283dd0916430c3cd879f101e1fcc3e08725097e1194236846b1dc63b5c2d28239059a0bcc82b8e5a8473000c0358209039a08e42b785cd1dc218bc77386610d5a1dfa38fc20905e608ca23bced908ee3b0438f8ecb039a0f741228aaf012e000a23bced9039a3b2c1ee8e430b620e44001820900d61fc472d80e7091a11dc1e38ee50f3e174440547f1800601ac76c871f039a0f7472190c11dca122c861879b101e1f0425f846508da11ac7718ed70b4a0e5c02083bf812e0efa38fc1cd1d961c7c760824512a51b160018201039a16c41c8874d0f3608bc1e382cd090e05b48848cd9018a110477086c51f291c7e0e683dd1c8616c41c88003041201ac38f8ee50ba21fc472d848d078e1e7c405c7f30e4a415c16682388fe3390c38f8ee5000601ac86047c9806e40d47cf87268e3f07341ee80030916430c3ce879b1022203c38a87c1097e1194236846b1dc63b5c2d2839700820f0420a8003016739a406e80d71c3238a401781c1013a02ca387c52120311bc62e882368d8709140448675a09e176224cc4991c51130606b80028933082422082370b9a3b8224ac06b0923174487644778722421211dc6eb0f39000e0e68dcd0476093c765800300b2448c76c44298ba608da001c1cd1b9a08ec1238ec10006051e03c81458ba643b2001c1cd1b9a08ec1238ec10412093c7658003226a396a001cdcd2132073476c85b1072237341f08145090e0f1c3cf87f30e4a1e6c40787070476091c760814700e238a404080030851051e0e68ed90b620e446e683e1028a121c1e3879f0fe61c9411d82471d82082423b8003028e0b3411944779db207342d883911b9a0f840a2848705e20f1a214d0871cd105160e68dcd0476091c7608209049e3b2c89a81cd1b9a3b641f085b1072208ec1238ec11cb610a40388e29030a12341e3879b1cd2203c0ee8707028a000c04044299cb607346e68ed907c208ec1238ec1049e3b2c2ea82b91dca12442038b9885e31e6c407870701010ae610490aa847737340e683e91b9a10a47608057039a10a476085b305720e643788dcd05e2390c11d8e5b092a125c24c8ed719b61fbc3ea870f08ed12660e690a9106508ee1788e431b9a08ec2148ec1039a16cc0c288331dae12642ec90b30b02161476f8ee320da4254042870f0faa1d5484b90cf1dc912666e6818522750bc66e686f104760ae42148ec1039a16cc243818f224e1c443c687c90fe2202c26085d90ab20bc472d84991dca19d436c90d285e3373437884291d8207340c791270e221e3424387c921923b8c38787d50eaa130484b8ee505e2431a214c2b904761bc42438fb31b990bc60c28643039a00a4893842901ce1c2416688110d861e4c38f8ee10e4e3b5c178877f8c563b7a178c5a507521ab423282f1051e041a393c38f0b0e427215cc6f1090e37340e685d51db2101c1c885b100b20f1c3d0879b0faa203c3f78707223a449c7718e4320e640d42c08ed7072e012c889423b8de2121c6e681cd1d96066415c872700a2015c02a8ec11cb608242e984991dca08ec166912d20151c9e76582b9073237340cc81cd0de21dfc39384950932125c77285af10663b5c89d8cdb8096073466d8cd90bb242cc2c085851dbe3b8c23c83c11fe6424a393cecb0572) (ReplayFast.packedGroup 6 0xe9e21c84d7087d05ee01b83a68287039c0bd81428ef3018c847467b8c7e128c33d87790f29396e2f780a09c870a141614e2988f20b1270cc4790781385e2f880a1814209626e6c5c10d210e9e23583a699b70dfc1a74cd98672075a66bc2eb02dd263e15f847a92531d3439448d78b963f1a41dc381106714ec7b748238b0e176240bc11501ed20462c89140901f01042cd83bc901b170c2f0480986be3d7a403c37903cd201614380f6900301ac3e947fb88f21dba3e7c06d0f9d1fce29d81ee8fcf335466b84ee8fcb165c2ed47df8b420ef23eec0b700451f5629a8f6e8d270b3434947d38b9a43b23e8c1c11c2d001e390800687a3174c1e847cf8b8a0f423e6c0c70dd51c1634a87048f97174483347c987c242423e3c69520491f0e0db8f7e8d8716cc36147c180ae40ca3dac2091fb11eae1ac8f86800b0e5c00247a987ba44723d3c5c10bbd1e861cb909e8f370194883479783fe40423c9c69520451e3e34c9030838f06c40e341e38366078a355c6950d5508560ff8214839306c40e441cb8362072a1d3c38f074d07960d981e483c306cc0f0422b840208aa1e3c391078d08b6100822c8d831a5c36046bd8d2e1af23c6c6951f091a9e34a86a68d531a5435446bf8d2e1afa1d4c3e3075103b63c780ec8e7f1e3c39f47338f1e1cca392c7df0e491e263ef87dc8f0f1f7c3da47858fbe1eaa37bc78d0ded1c463c687108de71f5437947838ff61ea23b8c80d0ee11c6e40b871a8ddf205c377477f902e1e9a3a6c8230e991dce41187728ef31fcc4034743900a1d0a373c80f0dcd15863f385608eaf1f942b044d18fa613423a9c7cf09a11d363e584d08e4b1f44268471b8f9a1342199c78506651c663c383328ddf1e0c19940ed8e3603b2003c6ef000d1b9e37380068de71bcc00346f78dee001a38ac6ad0b3e4292376c1b721e91ba603290d68d9f0f7c40042cb87320b2a110c207044100c62c780308d671a6435946cd8a5a409a01ac24b00691b261cb86ec8d8b1a6c81046b5872e4052358c075201d03de0dd80f684b3082c12c46af8d361b22338c69b0d99185634d86ce846b082411a44138736104a0e8c1b703a1074e0db81d283b306dc0ec421f840e087a10dc20704350876103821c8467082411943bb872e0eea1e0c3970781157634c86b089831a6435743d187320f42146c20d05190866103821883d306e40f441ef837207ba0f3c1b903cd12f634c86b489770d6c7be43bd872e0ef21dcc39707710fbe2e7911487a701d486a43cd841643321dfc0710ef90eae1bf902a81671a6c816405f872e3fb2002c42f0779000e00180051db202cc02f9108846f008c2b88236862b117c24d41cd8296008a002c005077e073489090f71d9508c61479078839b000c88483bf1d8207341e682451d96000c18a83ef1dae0f54002817500d2017487e8e430462037416682251c323f4c04e803303b60eac06687170f210f360e68003062a0fbc76b83d51d8216cc00281750f9240d472187eb10221e4c1e68ecb075600cc06e8e18879b43dc0024315800a000c1df806921ee3b2c76e90fe800b001400183bf00d23f3c002831507a63b2a18ac0031d820c5402e9108862b3b04002839900060efc03483cd21d2073412290171dca02243a6880f0ef20c521e9c003077e067c0348cd9039a026476e80410076390c76b8e1908d639a41f181c1131e43d449441ed87c61f22002c003000a3b042e983bf00d243b2002c1cd0b6607b400183ef1dae161c1ea83bf0976405c77284bd007a03bc118805d1c520f4c243800508ca11a40988ee3051e0afc76582450dd20c4a1e9c3bf01de000c01e839900d20f4c8378573019e008a118c003077e405c77284bb039a16cc10085870d863b2c06b80dd1c52386404e80330982121c1d587970faa1d5440482310aba09c435b913687570efc0778003007a07342c3838f075513060e685b304020e6400183bf00d20f4c83785cb03b63b841388719046112f60e685b3040207b400183ef1dae0f5472183a90f2e1f543aa84c10462017425e44c18732000c1df806903da0fbc76b83d5071e405c77281cd0b66390c3e3848707a6172c7708271097b130471441ed859a07b48a2449781de42e20f6c3d500060fbc76b83bf202e3b9425d82d51d960b3403484c1097a390c7ff8497059a000c1df80691fa60b547658cd903d912f61df90171dca0f5400183ef1dae07342c3838f073201a423583a90f2e1e4c3ea88110fca1f0c25f84870ce20f4c85385cb0c2a3b8225dc1cd0b660efc001819b033e390c76582450f9110a603590ec877f396c25d83bf00060824035806308523b6225dc003077e0824059806b08510efe72d90ad1cb63b0436284bb077d0eae1d584a308ca42e477144bb8006025c25d42f989a20ccc17c87d08977000c38a81a11c8639a488480e700c202cc25d800300da421c39287f30ea61d5c25e472787c61c9a25ec0610166000c03681cd0b660804118827109791c560018061016601b438a875785ba3b943a8c5cf1fad1c5603080b30976000c03681cd1dba026472180411dae0e3c2c383e321d51bc61cc848707991b1672d8ec1039a3b2c12282d30ea21d3440787790c3b061c18a44bb873212ec00144bd820a3b8225dc487091e422c77243a9806e1c9a17fc06d020b172c7eb40b38166)) (q (ReplayFast.packedGroup 6 0x42a477847fb9dc6381c0a183e51e65050e07d804b062e050a2adc6cb0eb2099a18bc0fb055a3c347718e07047e090c1238ef11e42419c7a741438286389418b855b1e9d0c5e7718e0707d240947718e07211a1fbc3fd8f4f07d20c5a3fdc1431c4a156e8438f44828703ec02582ad1e1a38c47718e0702863d3c12385b30ab61fec7ab858507d242723e6c56321dd156e1568f0d1dc6381c0a18f4f1c62091c1ea9093211a1fbc18b45578ade442a18bc2ad1e1a16cc7718e07048e03ec02585d90b0216242c28ef1212a3d5a0a1c14307ee3d120a1c59b0f4e1bc207dc2ad1e1a3b8c7038e3100a6392c01480fb1e42090c0c6807f0e12050c7da8e63062e155c2df85b31e763d3c03b8ff5098700a41f28f7c862f38c47718e0700a60ab47868e4b005203ec7908243031a01fc3848ff1062e3d3c2618f330ab63d12391c0450439156e3788ee31c0e063401480e11d6238940e0855b0d8e3d5a2adc46f053e0422261ce4b055a3c347718e07005238c407d8f210486014c0c6807f0e463bc42618f44862f0ab478680fb1e423b8c7038e3100a6392c0148243031a01fc3868ffd0e123fa401a8ef10ab60c5c79947239dc6381c0148053031a01fc3868ffd062d156e1568f0d1dc6381c07d8f210486392c0148e3100a6063403f908d0fde156a0a1c7070e4618a4384820100c20b4c073855f04561f340a1455b87ce208a18bc04d062e0882261c7091fd23b8c70380290de20a6c01a82151e9e16542e08eba81f7392c7588ee31c0e00a48588f4f055a3c341f484390e1238c402987070c5210fc84687ef0e1a1f143858743031e16cc123820107163d6c2a285d9098607f40fd855b01f61f3284fc5a9213d42c680182ad1e1a3b8c70390bb1de208fc0148e3100a642c485a8084a16342d43848fb51dc6381c01482e90b02166c85850bb8de242e62ce9044a1633df479950af8092419a16bc59505ad42b629c8f6e8c8b191414650ab9f6a3b8c7038027043640562c085a90b4e405479950a98092169c84ac2c1043d3fce2d4804d0781366612c834e855b36641564fef8be209626ccc6f10b9a43bc37885cd21da00247718e0705d23d3c126821d1de10ba682286f0855b1bc42e682ad1e9e411487786f0855b1bc42e68e311dc6381c17482ad07aa0f848888f3a855b3b8c7038053212638941568ef10056020a156c6f10b9a3b8c7038d991b2a0114876821d055a01d42d48f211cc63ccc0c18f7f805a0212174c6f10b9a0ba477890ed001218942b2821c85d31bc42e685891efe3cec03c91170de23b8c70385cd0b1200ac3848fe9042a0a3c1748f21209e3d5c7bf8f3b00f21c343e286f11dc6381c7e38625090e15d42b28199097e11943334f7fa11a1fbc7718e0707c241ca7a9c5750aca199a174c6f10b9a36646ca823505de0ba431285f121a11bc637890951efe3b8c70387ef211a3fba378cf531efe42547f98f4f0de23bc42c485ad0bb1429e0138082a13b4244849c02700a6020a847c0ef057604c2378cee31c0e3d4c3788f0d00ae423c38386291fe63d3c30d843e8de3423c3788e6300ea429c799804d201d423e84a8f7f204b3b8c7038fef80023b8c8128e068de342547718e071fde38940138f7f00aa42747a28707207e18a48498ef11dc6381c02a90951ea63fcc7a785ad0ef2061479d908f214e3ccc1f586f0a14f42343f78f531fe63d3c2d68f7f20691bc638687c50b52013437890f8a14b0af410f46f188ca425437884bea13f013487c509d9fb2021284dc055004e42663f7908d0105424e7f98f4f0b123b8c7038055212a3fbc71280271ea616b47bf8185212542567718e071fe60fa47a7508f9fe63d3c7a98ee31c0e01e40398f0d211e38c2849c0852123423485d508f84e210fa845c1990001421e2cd83f720e9421602587faa0eb011c002506d883e1e0c3a94ff59fea3cca833c59d20af0aec10f504f853a413a7f0c0771fc141562ca9040a033171480c500b8b72009c805504f8b2608527f9c5e31e8a0fc479d8ff31ea540ce2ce85dca06317142ef502d850a0c12815c7990e22020a3bdc77b0625409e2dc822ca04b0654758502383263ac2805c271010641541164f7f9ea63dfc80550018b3a17827bfd0011e9e00247bf8f44a04306247584f7f9efe3fcc79d501987e20b2a801cee3031e381a800c0092006400479d5015a2863d5a805d00b1ea540467718e0707b63d1475dcebb1e65403e87685630439402e7718e0720023cec8058f4f048e051c786500b9dc6381c7ca8ef1047e3c3403c8f7ea0073b8c7038247028a3c32800cf451fe7110406d8e309fdf03847a24fed9dc6381c7ecc17f1d610ab6389821d20f6158c2b282ad21da004c11a825905de0d3a389c2b7043102d637387130169018603082d322793e1e01c83d91f0e0852760cec10fd53f4e2b18fd69edb04847b64fcf829e03da04cc069033e02627d9c06b0ef93e562ce821c9f0f3fa43f590729f0b00e42ca8f7d05361e6437c82149eff3f8c7a24f7d88d64502773c59520723eb48a04ee58b520872771c0e31e893b860be8edf8ef21234882423b81ce0274017839104761de276cc03f04313b5e01a85891fdd3b2e01b838f01ce001c86e4ec19fd20852734c11906c6145c7af42d78072450410a846505ad10fe2d98247045910e602b8247224d) (ReplayFast.packedGroup 6 0x38406d8a13171e032c30d8e0c8ab7032c22cc2791eae11220e5caf714262e840e580b108b1072e0e58459971e1424229878117461b548a3878c839717f4282869506ae06cc0e58b4d074a2e4c283852d081a107c3d287830e9a206c22c91070c923dc20e5c5fd0a0a1a541ab81b306ba0c7c591837104a644242ad87610ebe09f4380881b0396441c07c90cc874b0d5c7ec864b0e66207c88341fd8a7a05d40df835f03aa3ec42868e6303fa3d7c05b80bb0e86042c08c86c90e162e3c7028af70bfe18341d24e058dc615747db88d98b3e3ac430543a582ea237446c8b93171e18445a68ba10046192c028808b1e6238141d280809723297c89b899103ea2e6c57b8e631f623ea45c88b8f174645145d083590a021b548a4c6a9228f204c39890f6a28b1b8c0708552a2471b8c7db4b918a1a0d7c2fe85ff22461b8c5c851438a021aa289dc2530ab53ea62868fa90f0144e6323822ea26f297c4c881f1142544d60a086c122633d940f247818dc21e02894c6cb0eb2098a892d11904f1448e2fa85fd0bfe3edc05f8b90a23b01d4119475d86a209fc185821105461d7413547198b46086a139c36d03660ccc38c87750ed609ca88cc73d0ed90a5614a81ca9fdb141c7f6511784a6204c40d87650ebe1fe413a82630c67090431951158436444e2d385a309793ec605f8fb0a223189c7a8510b8eba0aaa884c25304cd441e30085010d5544061b38fb68f2714043c950ff86ce07523aec7710eb9435629590d4a1fb0d5432586a6a1f7114c284854ca1ef14b41ba90d4a1eb168487c50ef8c2e3e62875cf45083143a620684188dbb14cc36e854e854f0d5415386a68e731dd439c50e58b9a08d23f1c7e30f39435e23080f68f771ccc3dd50d58c2e1afa139c2df03ba09ca869c52d01960792868c45f0939433e5cd81f31425433632482c685c3089417050c7881a1122860c121058d42ee30c8f988eef1dac3bb4f999f321afa7bacf75089142c629a8f78a15741dc131509d84fe089438c876b04e9400e34b867304fe400a84acf6503c5422e3d98442a0cf14ac819c40d2041409630f86bea04703f40e342a79f2e0a9a810c6bf0f66112280ac40d083d049e0938f5e9c1b02c470650118f0a20aa392c7251055400e41686c09feb19cc35e4ff189ba11ea7f6c5310a9d3dc623d847f073e03e47b8841c9fb30d4427d80b10206072a7d6c5070a9d3ea6286835f01c2075a7d2c41f1ee33d3c0e54f5b8b8e08d27abc7030f6d3d3e3c1872e9e8b1e1440e4f3b8b4e086a799c04b0fbd3c867d282aa9e1b012410c4ef1826e19b41824ee38b3a086a731c50d1f5d392e10d82190ac600248764e258a1a075a703c0771fb9365e1bb831d0719364e02b83df0b7e021482583c68f9f064423580371f524502378c03f043910fe1fa87ce87db413c14e877a80031d1400042e98072413c7d684a2839f010c09981b7039e13ba156c06f1ee109762df822c845f03c4146414380ae020a07dc2ad01f6031437886131dc6381c6c98d97062e3c3402b81431de200ac11780830e121c1c7f4862901aa38941748f4f0b6616243cb843f227a085412e825b04fe0dac71842e98de203ec17483ed07e23d12174cf3b05d21bc407d83171e1a16fc1178ee31c0e050c778802b00ae0ab406286131b26365c04187090e0e3fa43149039042a1ba4116835104fe0dac1298e318dde1d9c13c42e982863bc42c48f4f0b020ba2117c0fb0de23b8c70383d507da3cec1f0822f1e9d0fb60398104845f1bc42e0901082871bc47718e071c62050c1ea81051e760f847a785c12001050e1178e4b21523d5c7718e070de203ec18b8f0d00ae050c79d8e31020a0fb47a785850b66012415685d90fd61fbc7da908d21c23ccc2d4821f0576422c79043ed80920ab47718e0707da419c7998f21102300b40cc9119094508be0a18f3b0de2172c1178f33102240cc7a748119dc6381c37880fb062e3c3402b82ad0e4f00a489390510e4d08be71881431e761bc408283eb1e89050e378822f028516ee2378810845f3b8c70382ad045e16ec7318e4b009242a415d8f57043e16147ad4e638b7608bc37880fb062e3c347718e0700ae0ab401480850e12398c15e8f570b0a1f22731cee31c0e00a47da9015043e01148558e248b7708bc37880fb062e3c347718e0700ae0ab42dd8e631c9600a404287091f6a40547ec85871e66013410e4fd9855a3b8c703822f0b76398c72580290f91398e71882ad01f63b8c70390a901de3d5c2c287c9005a009c7998e25013e3fea117cee31c0e08bc8118f20845f3b8c703822f05764084725422f82ea3fb4731822f2006392a117ce311dc6381c37880fb062e3c3402b82ad009203bc10f8581045d38c67718e0701f601bc7318fd91c613d6e2d48f33005a1f22718cee31c0e03ec0398f3b21763d3c1f086f1062e3c342df806f1cc60ab40008707104740fc3bc47fb8dfe1d4a2ddc6f101f60c5c78685bf1cc63b8c70380570b763c82156c0fb0de23b8c70383171e1a08fc1568ef0862f01c43e942ad8de23b8c7038247028742e47a740fb9dc6381c1568f0d01f6050c11f831700923bc20a1cee31c0e050c799802d055a3c3471880530de21fec04187091f6a128c7ab88231eb61b1c7a74f5ba11a1fbc75dc5b30bb13ac62ba86669047050c79980fb0b2a)))) (q (q (q (ReplayFast.packedGroup 6 0x66c0118c8d231a23c20e1cd6d000a0144605812b1b1e01ec6a2846909d2136c23d83f31aba16c42c3820707aa06ec0de8c69006e3df43c8903f0ef2323403488f5004504ae0028d6d00a2302c1f98d5d0b6201ec6a2858707aa406c69490a918d207b43e78245091612346848d9522563232028c07b1a8a161c2ea8207000a0f540dd81b7037a00b40958d5d07321c5c01191cb00a201dc3938c8d18d2061404287091f6a450487084650582363a095c07b00fa175400283c3080903a62d390a4819b036c623407b9ada01ec0708c2e80f735b400283eb1aba0fe4605805907ee35e42d883d50376138c26d84e9037a01ec6708ffb009a16a40668c6901d2472c127807100ea34a46238c8d093a4294246823b1b1e11fc23688ee81d335b400283f918160334634818f00f633842d4804d037a06ec7fd802707d6357402c83f71af216c41ea81b9010a1c1c8468629207e1fbc1e387790f52121c6468d8f00ea342437482cd214a06b40b640cd80f633840268d6d000a0fe4605802707d6357402c83f71af20f540dd81b701d20334042908d0fde1ea46c78479058103362d4804d1ada00141fc8c0b07ee35e412780cd043d03a60268d6d000a0fe460581bb036e05d40cc812b019b0aec694407b9ada00141fc8c0b004e01ec634804b1ada00141fc8c0b004e01ec63483f71af209342c483eb1aba0f540db80cd1b1e1ea43f5909b0f923fa4646817504620852066c07b18d235b400283f918160fdc6bc824d0b120fac6ae81bb036e11e409681750f9101ee6b6800507f2302c1fb8d79049a16241f58d5d031e1f22002d053232e0014623807300ce4732002d19720a60014646806900ee4732002d1951a8a414c0048d6d00f646dc605802b004e338461785a9000901ee6b6807b00ff038c605407ba39e04dc82980c500fa01ec8ca8d4500fe38d48e5407fa39e342410091951a8a414c0288d6d17ba06bc19d81b709b606e40708cb3185e05fc0ee809d00fe218c4db87090e0e1c2c0e181c1038a1bac066874318d203a4137826d210a1b2c25e8813147e1aa436d81faa39f465c829807900d647366ae83df181546560dc9195236e0f9460550018b8a40028dbc0e31ad9414e8298d791ada06e40718c0b19660fa40e550539ada038c6058fe31aba06e465983df03951c5e0dd81bd041201e4011455fa0a640e2116c23f010508ae0dd81bd236d033610087170c5208b411580cd0abe04fc37351cb9a12091c6bc51c9837a06e403880d2a38f090400151c58a0a0d6c35451c389c613a48e0c0790ba644847e391bf8572127a083cce7049a35f2003c007020d34ee69d83e3237d34ee69d83dd1a8146fe1eb8d58a37b15a42b58022a33f168402083f9233d23c624688f0a37715dc2b484510c1546e60dd81bd072e010401151b7840e00fc01151b59a9231b469785bb23223672636cce71a5e42bc63651b3831a0a6c4bb480d901a127a8d8c46b21853f2e7e58608a35f00442bf51ad890e0f1a8d5c1cb19350f1e02c83c6a35306ec0db804902590b06160813290a311ac42851a7872e0e64202498f837606dc26d84e9025a263c09551a58b42467a8d1c1dd123d46862d785d8a33f10b41de519b80b209248cd519d8486466e0cc8084a16f06ec0de90b68df31be42b0519985aa2a426c9c48b1b251d163a2807e800300040185197837246560e58cb2a32707046575105a20a01340208beea20b2fec01f8cd08f1f14441b2878ea187122c88290c2a3230af410d518f816207228c6c39d073212728c5c4f5016207247a7917ca31316842cf847a814f144c053809f09de0cf40eb518789f2408a8c2cf9d008645720b1c15f02c6008a8c1c5210d2e06c427c871aa303117c23e517f872e0e6c21a517d89ea405232bc6570cb615fa8bdc37d0a7205940f551798ade158c3335177881210042e28fc6a2eb0df40a981e6a2e714e40aa81e88f7f1bfc3df51718a7205540f5516f86e6187c7bb426b86fa05840f3426584d60c94132516d86ce1572898c3752261440628c9100a2bb14648ae516b82320b228b4cdd11dd2091c76251618a324582154c3310551459e29b86708237046c3764e0d86c63832866c687219945962348b9288cf119c3a6516382b206aa8b0c11922b9457e05f8f9ca2bb0d9c7af515b8196456630f8278a2af02fc0e9515586f61b848a651238a16448a8a9c5d1046945461b086e31b2d1d663b28758a29f0d847db51358a5e0dd43399134a29b0d7418f838ca29701c4119514584a617fc133c0b104cd44de129822504e9441e12980cb04f1433e30c8f70a19b056c1824f7186ea14bc35f4f578a66153a798c77105493ac61bd86df07192e4629b86c483972e4452f81cb15ee2e6c867852306be07547d88b93171e17fc79885191f3a3d7c05580f902322d347ab8ba306ea1b647584f578dbe365c5b8875d155d3cc65cd8b8f15ee17fc2798ba10c1a0d6436d86a910361d7c3fc84a717323cc429b8f570a6e0dec1ac85ff07161f1c31d8aaf1646184c12986d104c61a0c3438241049608d477e4f578d8a184c3e34f3197362e8436d852317460dd4758d0bb16451c1630b870521a9383608c81d09c0b168c10e41fd8a0a17f436a91170d51072e5c88a5f03fa2c8c0e586e30aa6072c57b850b06c21b8c7db855d0b3e114c30585eb08a6) (ReplayFast.packedGroup 6 0x41c8e482b90fa61b4424f817b038604fc6228c37189230fc1f481af21c1070e6448c83189a325c1188c92827f04fc2478d851aa231d42c384c3035f3eec86e413f835e06dc0dc813f04060814451885310de23fc1ab81df0d2e44a209fc13f18ea070c619413f80a612040dc823b18ca31c462d8c1f07d216bc87084690cf60e3c04e879914d204fc37b423b838630ac6188c2504630fa487081cf8c7e09b20e1c18500a602747658d411a9a0fa48649013010105ee27184e9093e00948828be517be2fa45f18c17071e437423580e7013a016c247871d11de1b9a03dc0630076068403d91c917c605ec0838be90572305c24784e309d2127c0dc90db17d905ee01d81a100f647245f18079046101ee031803b0342041c11d807b02f601e46ac8071038505ee031803b0342041c11d807b19ba00ac0c2805509c613a415c8d85093e05ec383808107aa0f7c1e88d5882f740fc3678fc51ab1041e0dd84e309d206e403a912b05e6448424d817280f7093401d81a100c601ec00487d3020e05ec8e18cd482f7110400180db187501ee02a824d00760684031807b02f631440c78029072e0fa427684e309b613a438b87e70b620bc43bc417b8b420e5c1f4820909da06ec27184db09d206f4025871700461f9c03a85b118fa061424687790f3e1f147fb90f5078210b4203407b849a0fa40d084e309d247040dc84052355018e01d817b00f6018c0e7407b97ee01ec603417b8076033410785a31c0a01240228009004a013410d87d3051e10a406d817b220a2fdc5f28bdf180e06441d4846b0f2a1c8408481c117d905ee1608053094a34946a08c6507ca066404087110f3205ec20a83f50c19129602983e9049e315c68d818f21c60ea21fac3f506760d2416384e306861ab430a84a5049e18bc69b44a589d2136c23e8d4118ca11ac30b8bc6885303348e480e4819b03346038bf3048a2fda1facd2f049e35f2160cc45049e30f2115c22b17de2fcc11e8bf684df343411f8ce6838b33c411f8d16834307140d08c0684db19dc88641c38386041c2208c45049a30ea11dcc89049a31f2118c03b17fe110460781c38b9a18f2066c0cd038508ae11582490486331a115ccf5047e33320e7cd25049a3332031c24f00c507160e28d05047e33720e2c247049a331a0e1cd25048e33d20d0cbf304822fba066c24f0486341203dc24b049e2fba031cc070492337201dc17700760334031807b01c635a41258002828b056c0d340638b8e1f9201dc0cd00f605dc01d80510bc6018a066c07b02ee00ec0a2805100c60ff41fd84ed09b6037404680cc828b01ac0e2407b8076038c690406399ba08f4682405180a2092c1228cc680a333341208cf48077138c27481b9007605d40d0819f028a014410482b92372127c834809707a234ec0e58c791952313c6528cbb00c646c2028c03b033e138c27481c300a2165c1fa880d087d01460a281c3073208ac01d807b039e01440dc809701c6072c1f18d68839f05140db84e309b606e48cf91b90a9a240442a81f310e901460288cf88387051401d81c30b2e178c04a90b70bb9070e01d809700f605140dd81bd0372072c69d919f1ff6070a0a2c08b007501ee0a28177193500ee0bb803b00cf038c001403b80f600ec033806b00da01a461c8c7f190e09046448dcd08823242066c4370126073c118860a80f700ec03d823b04da09bc16082f301c60332160c4e309d2322412091bf18fd09be0dd84e309d206e40b48c89048231fc15c9103094909b60dd81b902d632241208c7f1f8a08248dc8c830372321c1ec81cb038b0714214423b8b2e178c2ee81c5812642da03dc177007606ec0dc8c7900d205ac0b482f705e6326c03d814482ef00fc702407b8bc6138c27483f5093500ee0e2817701c600ec01e80d700f505de0718cac80f731840bb81b70372309c03d8c4083f7165c81841c581c638140e290b703f508c60dd81bd237907ee87686910385073e0dd81bd0aee15e401141c580d63814071808d0bc6070e0668002828b32841208cae819b34041208d6880ff1724312407b8382468a028ccd104823502002cd6d00fe01ec6a2800507aa01443848fb50e0e40fc0668d5d00fa101487086cf1b1e36542cc90c480a303346ae805900f635140288ce1007200141ea8145010104ae8289126819b01ec6a2805119c200e400283d51ada0fc46bc824d019a04ac0428145832a32ca095c12b18d201446708d6d000a0fc46bc824d00f635142ca803907aa0d3427681bb09c613a4384908d1f6a3fa43f79141208208543cb91a108ca0a3c6ca81cf185e02c406d8c47036e06e480b8cb3191a07744e240cd9ada014c066412b80a233846b6800507e235e4126807b1a8a165401c83d5031e3df4896879880a301ec6a2800507aa35b40288009007e01246058c69025635741f88d7907521e643888439028a3422095c051007e302c02c804918d2009400283d5031e02040288005007e0f0c03d84050b3a302c0e1870680a30714854800507aa01446bc8d6d07e235741fe8c0b00b231a40c7807b1a8a11ac2ce90c3025507166b6800500a235e41fe8c0b07e2357403d8d450b3a0f546c790e10f22070e81f86cf025743146ca4051840e01ec6a280051ada06ec27184db09d206f40288c0b07e635740958d8f08f611a40e191a9011e)) (q (ReplayFast.packedGroup 6 0x143c1d6847a99eb05840ae802285131a741444cf18a1e3fe2677cdc31b7609046dc4c7f98fe1342052c0a51fdd339e67087230585301e29783751ece1cc46034ce18586169c1634cdda0ee1aaa424c2851091263e129898e99af0eac5e64cd58a0217ec3554cd1858a168c5f14ccd91fe0d3a130c25304c1331e1b9915899671a3c42a4cad86f23dba654c50f0869059629c816503dd32862e7868a992f0dac1b98b86931f186c4c74c938e0220aa648c72f04c101c60388304991b0dc41b98a769913375c6e4824b1bb5321e63084910609320e27384d908f931066208dbd1cea091c7424c558b82315263fc2bf22b931e627f8c7898fb14ac8104c7981fe071a63ac2411ce931c61bc838c987b30f45c14c6d802608ca634c35b1f05302e1ba852f18163dc2632ce8105aa3a22630c2850601316e30f8f5c80df07ac0378f6e98af41142ee8c558b861b4260dcc1b1bc101c62e8807121d931462ee90450b863e8a627c5c30d15313636a8b3c989314a41ba809d0282302a623cc470492090c7324c479b7608f46dc4c41988209141218dc2988339e41278dba987f170c86f47738ee61ca261ec30f135530ee77f8de104923b2261cc24b1cc930de1878e74986701a40b74c3180ea1f4a617d0e522a63e8a615c13703d512de5cd84b71785309e2979028984b00241194c2384fa0b0a60fd153220608cc03a84a0983737541208e008f6b14ec1c087b4982f1a1c3684c1382420b22607c52b2049302e7b281e0980f0ca477881e098071354272843c94d3083453441cd82a207325ffc5fd04a6098a5fdc14b21ad2fde13e86ca97e714141ad81c71f2212ea397c75f0e5d2fbe1128ac697db01d48764be98a763de24d1c1110246008a434c50f10d120ce0b181ea8f6b1ed403888329287268c0a0894297cb0d1c19c82c496fb0434011498583d603d40b7413b930a2df409d8a5897c70b141638bdf809208725eec5fd15f529a61438022901b143c1d6880d08f5263e36683712249214e342885291ff103c208825891e33a7c00182411ced23be0228f9485130a241a748b7a38e3c0a451c0470781006e00d816e90df01ac1194331866209d2434c3ad0869218e052825890ab14ec1c086d090a71a042bf432b8a260caa424c37d069d049e1b18126901f050429481e0901b139421a47f38bf6450a3f2c7850ec11f561b18f5e8f9f0dcc85d470f8d2e1c3a218c427086110a636c842886871b641a1426d87b209b2084c3e50211029e0db80a68f7b0d5c8c5479f80ae46723cbc3df23351c9e1f187268e8716547c3472180ba402a38ec37320491c5e1bf90cc8e1707dc8c346f586a6408a21cc3e908711b9e01c8ee68dbb00dc7be41b581e6335a076c1b501d91ae61ab83a8865314bc194409d86de027216bc35b05ad097601c905480cb019412e46918b4e464233bc4fd21f919361b08eb08c8b0f9487045bb806e16ea093c513024d18be28586dc8bcf0de43ea42b586be0752078c2b501e1077e2d281de8b7b013477244e986c2448a268c51922d912961fd880e87a301e41e84221809a0882218c53b01660c9c7bc85c90d1d10a687b8fa71ec5109e1bc917087eb13d42a343a98a06463a1a4c5350a9d0d0e29090ee86573d7c0eb809f1f990ca61ba86bc813b149c7fa4007813a00bc00343278a760e0433842f1881a13ec26842e782a60df418042e59ede072a16bc50503910b0628b81d685730e043f9426f884e10c4277426d805a161c3e485b10b0e41cc01687eb0fd23ed481f914109560f1a11dc2e706560b92118c329064e1d4a115c02b0b121f22078c0f10c8907ee7da8fe905ad077e0258e18839f00e42ca9140838b172c31041c3851e18420e0c8b710d207cc42441af8072165481c417b803241820b4c3f7234904260c78fde80c70fac031407b8db61ef43544063885a017a01dc0451c090096002803b09da138c1a184db09d2018c2cb807b20d21bd401286130da2042411585dd0b8a126c1c581c502f60d0c27186130da234540b48cfc82f708fc3f38cef02d3122c35c8bd28213165c7028107008a1a442b6860b207611442f140259b9a41a403d85971a1a09bc6d1823f048638140838d2f18da009410d8d4923220a3c1f28d9d039e46d203dc59721b200ec03d8be917e6165c2718343069213a4862849f060e305c16e848f1b9a303c3688617170101ee01d807b021208ac09fc0491c0904262cb81bb09c613a40dc90c5033a04244c7800902d6432c24d407b80f6042601d85e307ee300a083c04d1c0901ee01d8be509b613a423e8bfb08d601ec01d859709c60d0c27490c5182e17746e6856f0b8a303c368866117fe126c356848b18361ae45e0407b80f600ec5f2846b006e0e3c5f982010b2e304c2c884a30f221e543ff90c5182e16f431f864d0fc21a842f3860880f700ec1ea83d703f62ffa031c005007606ec0dc806300f6083c2d18e05009201148c88009004a013410d828f020e04248828c0717ca304c2c383e31efa11ac3ca87210f8a1ffc86e910d17d218fc60b82f702d205cc0ba8fe6821304fc6328c2b1b0235040c7846b0b22130c3ca87212326042209fc24707d2308c62a8d1119f243840c7846b0f2a1c8408481c11941041e002807b0b46086c1478063232238140268049090200940048045041e00ec271834309d2) (ReplayFast.packedGroup 6 0x1a7c34e83990e5d46e66808d46a36f1a7434c8660a36b160c3e451b19a02357a8d7c417208146ae02b86c29a031a7c34c8d00a3531a7c34d81c4a34b1a7c34c862b1a0230327bfc3e71efd468e1f083e71a7946766aa83db1839313e34e869b189d466e1f18d3ea32f309c539519587ba0f8c69e51938d3e1a7410383970b5215fa8c8c5b10b6633fa8c7cd5b1a860f6c604518d8b0e16146a7510d86c244328c5c12d229a04ca8c4c5fb00f5461e2c383d920e545b61af81d08ca311a42c88650a2b333bc12682471cc9450e30c870e931f032c4c7512d86b217f403d50038a4613dc36d9002a0bb07ac0e54e758a6a0de40f54dd5805a16348a0448580d200f42424c3b9876090c11e8dd4845b00ac11645bf8b7e41723a3c7470429399e7338e75047e36f2893c50708f5376611e8dd88c8f0d7c32344e589ca135c23d512581ba0e9a891d1231ba2379c11e8ddca247448c12482431d89448e767823f1df9446e287847aa21f0d8426047fd86f21ff2886c6e30ab9181e8c486070d3e446a885cc6905fb0bf40f050c1850a0c6c86047db8db2185c7b186370ff21f6a32cc6050cb212f27bac0cb1ee9441636f83aa905b1a5c129882d0e3943f61a981c6a1eb0dd40f2422b849a08aa3cbc02b0f2d3fd61b68ff4a1df0d7c6384bfb821e2fea607c373181d43862838348a13b166486c470b86a61c2a382c6d50e0926de1b5909c80f713dc03d4921924224d40fb89b6a1bf271486ec1f71289436e4b284af1605433625c910e924307cc0fa8920a1970d5c0e44237841208da7e7c10d1f9d3e467c88792a0df01d483750c98fb2151a862c28502e51cd639a8546a177174c2bf4abb9366228e25c8ba2886710cc4514aab95762aa42538aaa957712cc2568abaa067139426b9033090542de27284d708fd429608c81ac9c23105c70848178a3212f2143c00d050e0454670446188c2205a424c1b91091426e4d18f5e9f9f118c7e7509580be0ee436485a5059141a62cc859d0589418653584a714e141565e984a7178d414e16a8aa0a0a311f423f865f077940ee895849aa067017c1645031877a003c2bf4ff9817a008a40bc287102d3f3e1438fce9df702c44db4ecd89ee13e427a8a1c9d873fe425784b9173131d663a8e66944313dc27c84f314412df60218b7c9d7f1cac35c4de58b420ee2451c5a11145373e08e804e95e7105c57947358e6a078266dc69b050a336a644cdcf1bca372c120824d191137966e7824f048a32226e5cdcb048e3afa6e7cdcf1bca08f41248c889bcb3bec11f8de49b9f3b3476182431b9d40964a984b9155d408e7fb89a5094e267a810c4b509722e4a809c4f709ea2992805c945096a29aa160c0bf0581400e2a3873503c50b861b582e09ff713dc27a84f317513fe64d284ad13213fde25784b51779006e009801a9feb14a40a081e4875302c42ff83a89f0f0d4c10882531bc30dac1128cc92139309e51581f113551cee1b783510d2e3782198c1f1184e1cec3b58619044a0cc47c34fef8c3244da7f3c25304e907f630c835703f93f7e2de87191f9741ec1d34d9589b636540124963948607c44b146558a2219542ae4fc58aba17d4324910b04c53eee0818d511ad93e1e1ba81f102723e1a7d3c71d1f1e1fca7c3c2df184d3e0e7c786a89efb44cc87286ae9ec309fc6ed4ed3a0f63c340e8413d84223b4a09dc13d0275250e2d386628c8f144c0eb42fb85f60d3a09ec13d12850bee17d86469e630c9c1af8c71070214ec0f582f7107602cc0db869b0c8e02941a74f0381d2169c8d74ef1851a0d3a773c37b06c231442cc85970981191e0798647051921be119886f00ea068a772c211158d3b2e0d881b313853ac62cf86688183145c08b80c09d0b14ac30b90329b0b3dcc13b483384a636123fec53910650cb61b787fc84b70d4412d829d05220cb270ccf3b0e3213026f0c61904a64272060c0c103a5376e12983510ddd1aae1aa86aa826345748c28130852f1d6c377829704c52f765ee8bb30bfe2c225eec5fb17b935e66bc8f829baf168c30344cb876e013a171c30d05c509e613c84590ece132c3774dc986a603f46a886f4854b09fc1524653a2e21a32153c6531705040632584fd02020a9a3fec5270ff936ee1aa87f29b7335b47c886769b47185c30d8b3c9b3b16cc89e43339e620cca321c6430d1536562fa914e982f0dfc60b472f8b8a15fa0b2c37d02c90ea6884872f0751363e3b883329b0b0dac30c85272005360605986a5864e3d8403f432d8f16207c35242e78b3e3f2a038d17502a601c4173427b8daa2da213bc27b065a09da6bcc2a1097535b61a984ff0206071a407c36d101d35a62b186629abb454c87286d09ab30dbc86a4d518e5a1dc41514c7598ea3a1263fc36518fe0e32329c6731795193e1c58c7e8ab3194c2ac864e8b9b17343104d4d86ca334425e4d49a05e33826a2c2c700920b126a0c52f06ea078269dc3650cba144425e4d378a1e10f427284829a5f1b941c64d2999c200fc16144b7896e26aa692c41d1e8a1e4a690c2451bc129be36a8b0a827b04f409c8a6e9a3715d42b6868e9a2f117c68ac3ad1f9134462cf86089a1b41dc35247398a6e1b4216fc73905bd34267b883750a5e4252670c2c319c20872134d07704d134062d186088ffb19cc36047638ec61ff267ec45f19f3))) (q (q (ReplayFast.packedGroup 6 0xfcc17f80d905ca32da1e3c0df0627038c60042f5a0ba32aa15dc1c50076037c15d8d61005a04242c180df00be1a7c34d8bab19fe4644123805705ea347c36185e51ac90bd606f805f128605246b142bb838a00ec08482bb235218c41c58da685770e640e2803b0212160c02f869f0d3a13642738207235234c415d857f0b4e11ec127805f1a62081c34e869f0732160c15d857f0b4e367c2348699157e17f454142bb8ba6173c68791ab1b49071601d862b0213037c8d891c70f461a7c34d81c51a02351c6c685ad01c6303401681091a8e017c0a48c6f1b2105262518f9f2069042668080e3181a00b402f869f0d3a081c3f182471a16174c88186b11e060b3417a8c8f1b2203ec247867a807710d401d8c29062635bc69f8699082e2edc69f8417029100ee69f843500be00ec022907b1ade087414785a71ae6042415d8c6308de16ec3ca87ff0ab217ec0a4c5fd15f9042606f8d57238e35ac022821d0b4e00ec6b78435029235cc69f84d90d32139c23d84690b15037e06f81091852011410e869b01aa310c2208f931ae10526691824f01ba3012084c0df086a04240a483c71ad616dc1898d6f0d3e1a6c2e88f0d0576348c1228d030c5617346b845d1882e35cc26c869909ce318c241846f15f217f45d445b78d3e1a6c1898d6f0c5635c42e68d03048e0914602901b1a450f1e06f8435062616740a480df086a017c34f869d040e35bc1e38d710b6e17a42e8857f0b86171c6ba8d030c4223bc6144621840216341c8869b082e06a43c8903f0fc216fc3378bb88ba3037c6b783c71ae205242ce84350d361c8c61484170c2e23b21e3c69f0b821a6c310414981be34fa084c0df1a7e05242ce83c7021203e406f84350ba2320c8db45d181f2136434c84e70ba105261e3810901f2037c21a84d90d32139c0a485a70ba3120c6b9846f0b172afc2fd8ab48293037c6b583c70b1a037c02f8723185205240d443c781be10d434f86991bae35ba189c69f0d32375a0a4cfb50fd6461a084c14901be10d40848313185201247028da91add0c4e06f803b1ade037c21a83c300be1a64391859d08062ac455386011501042606f810901ba30a2084c0df029204fc6b78417021106a601991ae8213037c084414981be318a084c4351571037e637858b0b6204240a483c300be1a7426c86990d36139c103847b231a208c6a785d90fd21fb481f8ffd0ef232140d4846d18ba037c2028bfd18f61b3c1e3828f0576354c24384ab1a3a174418985630d2506a627384d908f6017c0d448238b16042413684e709b211ec2d8805f155211a42358c1518e6037c81a8c9510461fa2554c4e709b211ec0848abc8b1704240a483c300be13642738d4318de11ec6c1846903532aa40718404821305241e1805f0d3a1a6407184050b16350c604805915ea169c8548c8318ce19a4084818f08d60af40d490c31a4e361c121912b1a0d2bd60a4858b1a86038c1e1840500be1364273847b22ca360a2c5c0e30b162ff41238cfb175646922c5cb8d01c61a7434c8edf0b16169c85482bd190619a22c5cd0109ce136423d81490786038c202805f0d36162c6c88c0d08d2091c5cb8d0b1756185c6c6458b89ce136423d814901c60f0c202905715ea162c60a4af580be1a642348b950bfa2bd282bc149078610145d584e709b211ec82b862b1b3d415e02f91649dbf2fe468082470fc633dc3158bab1a612e360a483c301c6101402f84eb09b2093c5fe91c91a023b7c2d390a90e46320c5f3843d17c211ac20b8b8c9dbf2ff41e1840509b2139c8e040df807e0cf426c819b205e037c0eb4187830e3b7a7e9c0e3181136a620b8ab88ba318a434f869d0d36221c559857f0ba2172467d8d4b0c3e0192699d05d1989344e34e869b0ba20bd43454c7b95622aa43258a9298df169c8cd4083805a020a5e4d05d18f52eae34f869b0b99267602490568fc734ac1278c0c8f4734046bd479d849e00b40c987c88b17091c68941498b3a34042ee85c32336052427384d908f613841e1849b1b22351c8dc80fa8293139c26c859d233611ec8d18d01208a17742e1879d0b5643647e983910bd205246a78cfb1aa6162c10086cf0c7e1f8a0a4c62d0b3a17742e190d9175636a4689899d0d9e42bc3d18d330292090c8314bab8d321a6c2348617175617ec5e4499d89c20f0c273849b00fa36a46d58c73091611ac0c7899d071606b23cec05f1a9636346d2802d0b1a1b3c3ce8fb509461b746cf90a918dd468e8d183fd0bc5468e2ce83c309c213642738bfd234630542ee85c308f6126c60c91b988d2122c5de51a38b3a466e34e86992152320c330405fa16a017a7e9c4eb09b23404477843c886b13ac26c8437007610d202fd19b00be3f4c2de918ea337017c7e985bd2327468c60083d917f9017e7e983d509d613640bb80e301ba10ec02f8d3f07ae355a7e9c3d509d613647e991cb232646e40bb80e301ba10ec02f919aa373471c8dc51cb87d2471c7e991b98b7a350a8d2cd4b0c5646e28c9cfd317fa464c2e58c11238e469460451c99a0230327e9c3e3238e0f541f28c0900da3f4c8e383e50de230228e3c2070b3a1cba8e1d05d196142ee34f869d073242ea8e0cc1508f64592847c049211d328634e869b194146fe2c383e70cf1250e34e8699057a250a8dec0db1ad544c629791308e5f) (ReplayFast.packedGroup 6 0x64228801e80430d5c63c401f8a9620da008c571003219ec48285b70022007c06185770ad2182c010812d072e181c3498e3b10a23a42349c5770ad2182c3038e3b1c261d1c05888a08c0f181c25a85ff1141181e2ff88348b570c648164571873215c42b48fb101c616ac2ee91a68b83306c11f824d1e1115ee0da834e87370c7c8b542ef86ae08de1b9882c80330e6433d890507360e5c07180e10af61b4c1c580190dbe20e443f8895110614843e785f50bfe3eac44440198af60e2c36980190042004400f82370732038c2b4821d0cf624142bb85710c120bbc44d8c892246177c228869285df15ec1c5838507121b4c00f857704b20e6407186070cf624142e0883910fe220c432889105de094c0d983710d2a0d6423d81b710262fdc1a7457b80320084008801f046e0e6407080e30ad20874303867b120a2a9c443837b0b82185462884d309c615ec7d78a8105dd221e00c80210022007c11b839901c615a410e86070cf624142b888870bba15ec43f88951106226c29087cf06c217d42ff86b3111115ee010857b1912068418e831f051a250a44dc87f1122225444185fd0a421f3a443c67b120a1b6448b45e186f63e8a2d5c67b08ad0e662d585d10bc215c42b48399072e03742ee84028bc30e6c1cb8437115e0e9a2d5c5ab0ae215a42f085770ad2182c44d85ab1e7e0e6479b83971e5a0f642b480210032004400f8237043a22dc443489b8b56152c44d85ff11a516ae1cb83990b560ffa41fc5ff0f9d164e42c883f03ee164a307cdfd047e3c12303c60709b21a642bb85690c1245fc307460781b61a6434d867b0c0e1b9455383991896359c2208da68c1f15dc34c85690c1e1a4c6b7494387060e1c4a148d59f1e1e4a41bc8d5096a20da554c36f0e1d24461ac88eb9f063dc2457c5770ad22aa430542ef95ea0bba349c693115e17fc47548458db62442177c84505de224257ac84503e6219255fce8d1c223a82558d193231d0ea61ab83a88f7b17fc3de4aa98a2a1822553c5770ae21892540c69b004215ec1bd86df06c245346cb828d128715dc00f8d98923b096477842ef8db60bba486c3c5088524263bf917c91eb3afc3ec48ed86320e32472c30f042209fc6e448e18d9a10347ba48238582208a2e0c5770ae214ec1c08f7903d618942e048dd8bae18ea45ac50f0242120a44fc2251cf521b62fa843c8547363c15148398ae215a400c801121da177410e8c889047182c88041d986ce0762163c35d058d20461c091708fff145c8ab441d8fe617ec40d878308390e761cb839d0cba144424147ed86ba0c7c8a6833f19c11f8e04b81ac8fc30e5c1ce851108f90b1e1428319058d1e8e142831906ee0c023c8c83f03ee24123a3c74701fe02c441a474791c203fc41c4735988e399a367c37b22991b0e271854e8cf716ac33d45938b262442349c5fb0bfa227a33dc54b07320e5c33d83ff11b919ee2a5845501b6179c45a889b10da072c4c745d191ba152e2e8854a8cdf0de4856454b8732152c33783d707c63cd2337c399072e3c9c1ee8f2a8ba3038c1cb83990ba2152c329c3df07d20f9479446518a6e13ba310c3d707ba37ba303c60712121b5448646078db21b6c48e45d18ad215c41ea83990c0e0f5c2e846078ad215c41ea8397073237ac1ee85db1bdd17961f18df48ba30f8c2ed8df48b9b148c1b687348b8315c42bd8155196516de47084b51071164e42c82ef8b260e5c1cc8e8b05de152c74783e11b7e038c746459385de152c2c983d907b6370c0718e9e8b270bbc1cc854b07c63a6a2a5c3d50ae215a42ed454987ae37ca264cf910d7111ae10182050ddd0bbe26482ef08d623d2264c593120a14147b184c911ca23741cb87d90e563da416b91c5015617d422883a689930bbc26487d90e563da416b8417238913262828f6285df0e5c74682ef120a237422888e506b614148c487f30bf6132487542ef8b6e0bbc1cb85490a96329c6528f8a8b6f0e5c74645ab8ae215a42ee4593872e0e74283859308fa169e32480f917e5164e1cb839d224d11ae234846b17e50bbe1cb8e9684730bbc11c458b8ac615b4305455f8b2600e43a386508ab301ac76e448d80aa1232251c0590056157a246c02b03060924042448b8cba430223dc3590bfa13dc3544475a162194a239c58d035111be2378e53091e3a72237c48d0916395a21ac4351c6e11a471e443588da11ac74943c7885a167c1dc847508e61ab4303854908ad0c4e56385d717350bfe01c91408577142c88641c58fb23d8a084c7791901037e6498c0e807716f401d40d98c56358203cc2e51961017e03c87d28077037c01d80d900be3f4c8e3831280bf036401d810901be017c0e28d3d1ab60e3c2c6859d057642bc4a18c5f1ac616ec3c885dd0b5617042e185c71ac2359467f85e90c7e08043f042bb81be0d141a58d1f0576170c2e38d6519fe0c0c12190528577081c34e869f0b3a15fc0088f94838b03648e381c50576349c12181471a0d0aee01d8109238e03648d48d7f071618b46c541c581b2471c6a1803b021207144a18d831a86136434c84e708f611a455f86a30716362a0e2c02d0b1a471c02f8d27028e341c02b879f10221c246c18fb50b4e42a40d486dd0e46383a06cc0df038a036469e91a91a9503660e2803b05760f1c06c91a91821036602f84e1068a)) (q (ReplayFast.packedGroup 6 0x10fc14e82d301120fa45f88c1507c62ff42d29085078e41d41618be7181a2f8414d825f14fd0b4e1f48bf8853b0fa45fa408980760d2c19e8649058a0a7c1a283e917e20a741ee808918020fbc1808beb05a62a42181c05907da2abc14fc03b06060a7c66743038076092c1228cca8543026407184e109b21a6434d854d0dc90a7e125824119ed070e0e185fd0bf62b820e1cb570bfe2baa044cc1900762fc45fc834506962fd4181823d233101662f1805880f300ec03c8ccf19da0a7c6294079a0920a741508c5880b3004401d8cdf07da349c34f869d068a1a6c1a585af1812092401580591a0e015c03c86b10386361c18182d501122214552874f1fd2413c6c185810afe172c30b8d7e8b031a64551803b19be00ac2c0859f207217f46bd41c38d3a0d1434d834b07de173c180868a80f30fb469385af00b2341c01d8cdf1812092441a869b0d762aca02cc4e1068a01648e18c0900b21ac403c83e51a8501e610490bb1a4e322c0c180550076337c01582490b4a360c3a2904e80b3082401d8cdf181200ac693824903fe0cf41a5807500b20fbc85d8d870b0201e41f28d430b4a16845d582c51b0635ec6bf829d209e18fc46185b50bd21be203ccd270076337c19e834b00f2350c2d282c51b060a745a640798022066401d8cdf049213841a28f8505d2319c6c180ef0b3e35ec000861c80b300ec66f8c090056349c12486991ab60164358807902ea02143848fb51fd2413c6c1867d1a8616540e186788cfb00ec34e833d0d320d2c331d0850b4a0b0c33140798d62302433e80788d63356c1ef8c088cfb00ec66f8d27067a0d2c33e9085058a360c14e819912ed19f601d8cdf1a4e0cf41a582c32366319a03ccab100f118766168043004632c404f82e480f346f4270834500f116be0718d6a845b015c116455f8ba2258c4f3449f87d22aba246c731181d10fe1f48c0487db0e2c04c43cf807633ac1268c1085bb119430841c3842a11940e1417b8c36185c59b40998fba02646b38791183a0f8401d8cf302f6162483983e100b200ec679802b213105ee01d8cf3049a20b204cc7e1079e36b427083450696139c04c8d5502f6326424f848f07a2346418382dd16de0f8c1f28d8b087e30720bdc099079e36b40bd8fe11b1505ee01d8cf31aaa165401c83ed0d3a1a642d783e3029207b481a8dab18ee1fac15f80ef033a3ed40fd82ff00861194758874681330f3c1f6817b0ba617146c5848d0abe0fa404c8c1c8abf0f3c0bd85d30b8a123468c861d0abe3072246cdad1a3213841a2834b09ce326424f8307091e0b745bf417b879e36b401d8cf309c2139c0bd8d8b0b1212348d087e90c5219f464c849f212e0f4468c467d879e05ec24683ed0abe307430e86b11a31187601d8cf31b5a362c2c491a100561fbc8468057010a0654662455f87da02660208098891b05ec6c583e9183a35dc0368105233e19f20bdc69f0d3a166c0bd8fd6879f13841a283ef1a660f3c6c585cf0ea21a7c34e806d02f630742cd83e51aa90f3e2e7848d079e3072246c3ef19320fb401d8cf30056093402a818507d2021438386291a26328468c82cd1b390fb669c8791183a0fb42468d8b0abe20e401d885119e5157e6d6848d1b160fb43c88c1d1a7200ec679855f1ace440c30e467d9b3618ac6d3461d9a7200ec6798c1d0492414c68c455f8b12092401583e1045641cc5b8830d1d81123669c803b19e61e4460e8249067a0d2c0cc848d1b5a18746d582c5053a18fc5a688c10f82157c1ef8d191aaa359c2cd90ba8c3b00442468dad0f22307469c8199007633cc124802b0d3e1a742cc861d0afe1cbc2e38d671b26346230ec48d1b5a1e4460e8d3903320fb401d8cf30412346416a87c1118e0a6c1f28c77210a3552246cc4f07db1e4460e87491b1620dc10488451ace42ec01d8cf31a7200ac12482cd10b20fb46d585a51aaa0f9c1e8867d193212343868ffd0c3921663c88c1d033234e23a4c837041221146b390bb1a7200ec6798791183a092401585990b3636ac6aa904f0e923fac3224845802220dc104869f0d3a21646c585c7108a15fa42cc03b19e61e4460e8d3910a308ac0c98cc4906f0b3469c803b19e61e4460e8249068a0d2c68c830306020fbc6b386e9106e1d52422cd39007633cc3c88c1d04920cf41a585990b3641a46d5919d053a2a4a41ccca11acd20de8468796906b0d141a5866d06062a72416c79118391f8601d8cf30f22307412687dd8bc6362a3c8c0e31aed1d1e6aa8d9b007633cc27584d9186a10f412f8af28e730dec39c426584220992349c01101723fe233dc01101761f72303c00d211117462e889b903ee24da2e8c1f303ea248a2dbcc0f1eca1b322d5c4d909c215422c9c53b003d15de36c839c8ae30ddc2d545698632401a2a5c5210e390e761b99142873339fc75a82711c4d0e5e18c864c818703e40e3401f8dbe1b1200cc6d70f2500462b888590022006433d8790802315c400c83990cf6241400880c306c2144400f86d31f6e46ec2e8401f802219ec48280190ae2007c06184f9072e1f5c3ec87310e56152c41a870b112e1e3c1ce86df01f222c40e3832321a9152e33d8905003e13e400880190ae20e5c3ec872b018613e41ab81c701f21f821cbc67b1ec62412061c8450b25007e2b88858802319ec48283990022) (ReplayFast.packedGroup 6 0xac01a8fd51cfd018e1fb8eab0882371c12780291d3a0fa471f81471cfe16cc21c908d0fde42cc07d80631d4900a671f84411b8e063c1fb8eab07d200a42d8846d1d0e093c76b87c91ce2160c08380fa88db0fdc75585b11c7e11046e3818f07d200a43d38e71009a03a475c858508da1f2477082471cae39fc03a900e8f4f063c11543f987f23a922cdd0a31cfd11060718ea487ef2004713859b1d4a0fdc3d38e351d6a110474e48239d4a166c1fb87a708823ad2400c0db1d49175640083ff8c563ad21f9c5d507e6038c1ff43f387e63a9240bc6011a4920562278ca88ffb0d9c40b431583d2079c269831482df0034004816e88ef00fc23b47eb812e06aa0fec37303f918861ef86208a971b642a5456986ee15a2245c365091506760ce908e8cb3145432c47e78a5e43d23f0c03b19c511ee36d847a84b7097c12d47cb80de2612198c36b06611c1629587048d570d44419469f86a635e2150c3630541188e1b58fee89870d645ff448d8a6e123433843ed8db22b3a14dc53704e30d841bd80998dbe026400f420d89ee2b32105d0bd098620ea0e0c3ed0fad065e105820d0d360dec1a740518d3e0e142b9869f0ad61aac2ee86df0dc6065c1b086990af20824105820d040e0a6c1a781a10716035c3118051195e35f46228d0504e20702355c69f0dbe0d8434c85790ae6082c10686ab0f960d3c31188811126186465a47cb870a1a7a355c69f0dc60e140cb829b0d551a7e0cb836106761a642bc856b041608343e587e1069e136c2718cc11b2a453c305886110860bd434f47e1911a15e42b9837b0c460ddc19d82090fc222fc46782250c363c4a3f0c37b06ee15e42b986231192082445c86190fbb0894789433b86761b4c34c820b041a1b64489836106f60d3c6ca888c8677240419d819710e90cee317833b0da615e42b587dd0a620bd430584e88677142c36985790ad6138c19d82f50c163eda3eec699122623e41b086171f1a22e41bb80cb226a23223e5c5790ad6208a0cbc1b90d32065a3e0c0cb0c3638b23cec38b1d011e5e129861b102a1e32361c4db0d851e4630d84588ef7036c2a947518412081c334474f98ca3af233ec67d11311d2633285071fe1040613f81008e8f148435f41d98a3207623a2c6d50e391d0e13f82368e5f094c821470d83e635b237cc69d115a17ec44e46bb915a1b6c45346b188aa1992355c84310c21a7e0f9888a8d3b17f42ff88e68cfb17f44664679920e17f4453419786f20d847c6418b831606540cb8db28ceb062c0ca81811b5d19a68ac8cef1cf208fc735466390b617f44234657836614b4206906c8cab113c2a9429b836e1a641b38f8c806b0a6c01a81910ef50b8e13f82e28c7f058c806461d8cba3db22f4c36d1715152632985490b9718846f5457f802600242bf45b58d2a13f438d45af8a6a0bd2225c3c5089516061f687288aff14d40d480d103d1139e2ee8c888133026433844c3819e0042242c35f0a1a38942428f5e89233dbc0378134891b1a0c33f8084890b39d41a685e6852f0a5c355443f8a661b841bd867088670e8420c43ef8e563da46348f890d4d0fb67b386cc879f3dd436643c788aa154a04ac5330c4d023e04a808f00450eee2718f8c869b027c021801086573dbc18ac33503ad0c162de8177074d02662e48fb70bd60262181c3a70442000a180c3750daa4352003cc69000e0b5a17fc53106290bd628484530aa10ba60a681570d250b963478cdb0d110ab602384330782169425e401180220ab216ec0110ff90b4e00890308543004484d429f802229a214ec0110ca907ee0088b7c83db00444d141cd802233d20d4c0110399058e0088852826b0044195412b8022058a08fc011023d03660088656816b00447e64099802204d2042c0110afd008e0088022805716cc02b8589049200ac04c913d016a02141868ec11d7502d62c49090813316cc2c482490ce902267eb856d082500be01780e7016901e609584c280b301041dd403980720fb401d869d067a1a641a5866301321a6c5d180d9011201641f6803b0d3a0cf427083450696139c1628b4d00f2428c3e5849b173207b418281a883db1a6c5d18075090a1f4c30b83ce83532dc4339830b1a69066e248830504650156015805501090426246881281b3026455740398132022402c83ed01b20a742c480391a3a34f412585b120e61fac3f487ef1fd240fc84680350ef21e5c62e8c85090a2ff201cc0391a3e04241268bf901c6348a084c5b10b1209b483981ed17f21fac3f48c59033640fc08440398b121a74270869b09ce092c17481a903f609b46b1829f0072162434e86991f6a3fa417f825d035e0854232828f0cd2167c2ff8d5e83f7162434c8c01182a1d0c839828f0fd63ed416e82fe8353092c2c4869d09c21a6c27381a903f60a7e3f591a10f9635920fdcf8518be13841a2819b05e906a61258f8505d216242d8874320e60a3c3f587e91f6a40fc17f877908ca07ec06e81a883f713841a2819b179106a634e869918e6308433481a90b3e31aa0cdc0ef033600f40fd429d807613ac27084d909ce334c3f385870076333c2708345193e0b943ce80d717e1036685180888133022402c809900b202241f483dd214630046ab919f1abe2eac06c4099a1464652044c05907da026401d834d067a0d2c14f82a10606))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7cc1d4409b911e1b54449405580aa242c36a8906810f01e4891408398763bfc76a823f1bd1020610482071ce601f675682411d0101e633c8079115a219c2fd81f3113a3ec442340798cf21a742fe887903e63ec4331406b8412081c7878ef3047e3822032c23d1e11018e78e8eff04823b52030c3590f261804855405f8b82306c76482471dd5015e2fe904680ab1b6c36c891880a7136426d8f8c806f1f84685823d1a5500d62fe887c806317f47aa402d8b7a0124240402b8a2a12f2013d0e522a61aba000c0271d56000474a802b07ce03a2015cea50882371c0158e9d0062000401b8e948057009c755805f0056009c755803100023a542208dc7005a052475c8587006a46fc23290910882371c01880271d56000474a80530e4e38fc8498f7f1c2a05d40cc818500863a1c24b8e56806b00c40138eab00023a542c38fa08063015407d80350062371a01ac0571cfe009c7558cbb197e093c1268e87006a39c2018c031004e3aac00083f280af009c75582470482371c0bb8e7080ab00c400080271d56015473f824707e6371a02ac0271d560154738824d0baa371a02ac0271d5601543e983fe80ab009c7558cbb197e004c004806b1b8e093c7438713043a158c2b2823504b208e2018c4411b8e00c465f8cbb004e3aac1278e87048e39fc1268e71006a03ec318838b1d7900d62d18e050436002c00482b721da15b412c8239046500c60188ea5006a000474a84411b8e00b43f7908d00aa3a748498e270596174c0a18e7e80ab000474a84411b8e00de013826d1d5500c60008e95004e3aac2c390730bb23a740138eab0b66166a014c5750c15009e0138dc70bc60ff4752402780023a541f280271cfe000474a8031005238fc01b90b91ce100de02b8595047e01e2014c03100523a1c0138e7f215e39c436380011d2a3ae432287990e2208b2018c0291d0e009c73f805700023a540168031047e39c48578ee31c7e0af40c78eb921c616ea018c0271cfe3ad475280e11c2a1c84015c0db1c4d00a60138e7f00023a54016802900561d54846879e805300a473880011d2a0f541ed90011d3900ae0138e7f0486015c0008e95005a40ac0158e9d0062395c03b8fe31d4900c60148e71004e39fc12180011d2a01842dc8eb51b9a03ec23988ef1c2900ae0138e7f0486015c0008e95005a41340138e7f04861ba416780650f3600a473885bf005603ec6e6861b1d6900ae02b80011d2a00b4100858d1baa410401587090f3d00ae2928e57040e000474a838f197232f41d186dd1c7e00dc02486eb013603240088e268053009c73f824300ae000474a802d197232f42ca802900561c243838fb51fd218a481f825d039e06bc10a904f09f60a4414c8ea50062406474e80650dd216fc12982d108b6149420682f880633ae42cc80011d2a097420a8629004e00c404380fb08e600d201bc45d01da0bc2018ce7f1d6a0e64813402b804e39fc02b80011d2a00a41218082805300041f28e94804f00ac7d98dc700023a540138e3f006e0efc713805300621c247da8028806342d4040402b9f66371c0138e3f031a05e474383d31cad009e75280270b8e00c41f8802a8063009c24383d10b8e00ae5f6846e804f009c752802b1b8e0ff42ac402b80023a541e98e5700521e543e2909d1d720f940c28469097d00a60008e95213a191475c4027804e051c74e40279f66371c74385c707860efc3be8bed046a389c72b826b030606ac250896f01962502000c00107ee3aaa000c0011b8e0fe41094001820e000475580271c6a3a72013c0011d56009c11f8e7f077e208c71340278052000475583df00963a9484381691c2a03ec2c7825f09450006014821307aa00ac73f80631d3a16c400081df1d72009c738824d04561ea40cc81850fd23a1c72b903f00ea0bcc8d68ffe804f00a40008213005639fc0318e9d0b620f542d48027133a3fcc03a8e8708ca061c72b40019d4a084c1ea8029085e10b470a80fb006239c4126800102ea06140778e56806310ac2178213075e0eb40158e7f00fa00a40258027133a005403a81ab0f8604b2015c21307aa00a42d982470056015438487071fd240fc09f83ad1d4a0fac217842d1d3a385407d87790062395c0ce8e70827f015484687ef048e084c1ea802903be3ae42c28eba80ab084c1ea8055045a39c2077c0ef00960eb4217842b0f8640ba02ac02b087200a2015c24704260f54743802b1ce204fc02a8e1501c23a9209fc5b304260f54014908d0fde44fc8548eb880ab015c1ea90a6804f00a40258027049a403c738402780c63a742d8821307aa00a402580271d0e403c738871f1cae06143bc904b00a9009e0148199045639c42d48723027e385407d80272369018e03182138882371c24f802904263a1c21c8e71049a09046e385591cfd10e62d4899c842700a4025824f049609146e38e711cfe11dc2d4909f0242087a083c5bd1ce103a62208dc6806b038470a402987ee3aac71f84411b8e0fa40148e9d006a3a1c02f81071ce2013407481471d7239fc2c282470425041e1fb8eab00523a7402f84411b8e0fa471f8589049a041c1098e7e820f0fdc75584411b8e09340148e9d006a3a1c71f818f07d244840d2894f00c70fac752405f8b6616b473f805f1d6900d60148e9d07ee3aac2208dc707d238fc12780631ce2) (ReplayFast.packedGroup 6 0xb4e26f81ae82570d7c1bc812a855b0d9c28c82ad03b2012c0ef83c10b421ff2136c21d120508ee112823a845b42fc7ce915d029220ea115c25308b1087610e822d045612a446d421d843a23ea116c22d11e6245437085071ead08b611682d3043a0e441c988fb060221dc13686170daa110c48786ff22a220a419688ca845b0b4c10e8e75216204dc47988fb11964384293822d0da61bf4413809c85a7087411582d311b50ca62299064853b0dc414e42f18f5a1ccc35c4051881e014212fcc690a0a24a210ec53105e20874286854f05f2238c73180ab0dc2047c369825f07260e3c280841b0f060e5420e8231060314b443b425f823e21ec136891a843b097c48a853105e20874211862f0c26243c471885703620e3c1ca839107261a542fd84190f4a3ef43a684470a5a031441d887684bf14c4178825e85f3142c371854e84bf087417c81b104be1b4c36a854f0a16217210ec4f1043a153a12fc32f04bd0be630b852b0d2e0e441c981fb0f62110a10ec6e3043a217428188e885e314c487d42e98f7e1132173c07900460edc23e42e3891e0ca2169c8fb096220f2168c49d0b9e0b2a160c697072a0e4c16942b78d6e0b3415b425f87220e4c295825f21a90a76065829c856f1a34339800085370a1418d871684570b04295822b056e0af42f380c50a6a0b0414c84550aa61b4c171835b0cca0b4414d42e3872622f430f82dd86e631f214dc697037e06c41ca83930e9a0a6c40987f285a7303c295872485a3141427f88f6858311541508914845708ac43b811f10ad0af6371850b06910ade1158876853b0e441c9852d088a078a115c22b0c5e24541e386d304db14bc1c8839321ee097e30b908a845711541158552845b0e541c88673092508ae487852d0dc2245411686e1053a1a5436981b3045643dc12f882504da238a14ec8570d2a1b4c0d98395072607c4282835b0e9a1c6c39488130e6e31a437a86a72052192407c81f102fa350446282c711a109b628081fa84bf0a6426f844f024e0eb443482e70e9108b6487822d089e0a6428d84df09ba0a7434a81b3072a0e4c7d8825f0e9a1c6c4098825053214cc26f8655089e09b48e285f510d208aa136c30110bd097e20a850509fa20bc136884f1a2a21a409082e6845b0a7422a852d05420adc269869503660e541c982bd045a14141ad825e857b3ebc05588e30d2a0e3c1ca83930a021d343d285fb084108b634a81b3072a0e4c426885f0a0208b215bc29d08aa14b4150869503660e541c9854d0cca13c4286874d0e360a6c40988250fe60d6c42f871d10950a8637085528537237c426835b05350a7636983c685371a541ca839309fa097e3a6881304bd0a662848fd084e3025c0d2426d909a33e4427425f8fe6238a12ec687094108b61ba872521a908ae36981b3072a0e4c47986e10a5a24542da882521ed08762828501109908562fd91c484271b842a7420b8a724342104c35d20b5081e78e8e0104863c22100c6f50ee60b8a0fdc393072a1c6a03dc35b00f507b631c88211ee1074e5cc84b31779073628584bc835f041c66c80a883532d945e1864b17a906862168de4833b14842918a6c8333054c8ba81a3019e034403c400f86f60d8428a800e832f382c79182431e2106360c68b9f0db62e920c6c6d90daa2e7204cd15f0b164402007c00f0131061e007827082f3003c14d4169801e12320b1c00f04150526007834c8287003c2bf413f801e18fa047c00f011d04d600782e88257003c248411f801e1212083c00f0cf503ee00786928023003c00840ef801e0b72076c00f054103a6007829c81b3003c0fd40d3801e07b205ac00f0399026e00781a8810f003c0b14085801e04d2040c00f025501e6007811e80d7003c06c405f801e02d2029c00f0f41014600780848047003c011403783a2074c19a84d303d500d61b98f76806345a4012c0251e0e08fc6ff4025849a09046ee401786c60b02007c5790ae615ac1048207002e00dc007802500a2017c30485df00d61be4228860f0005009601b85790ae6189400b856b10fa220430d80510c1200c4447400f806e15e400b856b01c601443048f47001e00d4447400f8ad615e4028860901ba038c01b85730c4a005c104857d0df2003c21d84df0d8a1544012838306ee0de433e80790d161d3a012c0e3001e00dc02886f901ba15ac2bc86090876137c2a884eb004a035c00b8209040e3e347b7838700f23a24739823d1d01003e2b5857900a2182406e80e30df20e9c06b8037002e003c26985090a1e43e41fd8081195a01e2012c56b0af2182426d8024806f15e42b986250ad60e2c1c4838500a2014c30480d30136038c06e8037004a3e3201bc56b0af2182410484eb010e00da069c88f10fa22042fe861b000a36347c6409b8ad615cc104820709cd00962768025010f10ec37c40558bfa13dc823401d84a6331a00bc33b0ae615ac2ee801d0da615e410480170afa081c02a809b010e0e1c1c180d301c6036c22a84530ea206842f38fd705a6072c5588f8c81a7014c2d583bb0aa1021e00e809b00aa15cc2b585dd0da608241038c8901c6154a00ec33b0da615e42b98017040e007431284230d8a02cc35d84e301a6065c1ae838701d2021c0718003042221ac3e088b2810f15ac2bc86090412081c043873481d3223c36d888a8193)) (q (ReplayFast.packedGroup 6 0xf4e36d8a7887a329ec36b8a788793042433b43c386e2032c074408f8046023c8b143c18db21b6c4da430d86de0d0a080c30d020108be30f8d85181d03c64d2870b16c100a6078822f0ffa159c01443af93520e8e25a8bc087371b645e94395a0462f2a1c9c61718f9071639581c48723186c838438f8c36431a1c4c5ff0c6d0a261448b60869b0ec41d34335a0ee1eaa144c64b1779097e12f828885e3133c71842e987163df43ce42e5849e3482160c73505823102169c9f3141608944e942c18b3a315a023cc0f1451001e0238006853b011c37b4289808e1d5a136c0470ac1097e02386f284673d9c53886cd166501561ac805484630a2417241fb84fe07ea10ec355231107ee3b982e083930e0434c81b906c2164c36f8431014a439c1934169850a01c20b3d14b046601d4403413f8ae241bc2b441259e8a45f2074c61f20cd031e296861b11c100be02d80c70e563da401740c186e2032c801402f808e0d6c2828c6903921fcc01740a784323cec01640a391ea0fd2029c5cf05a5011e09f8877008e059c029826d0a76109c051890e80a7029c487804780a6011c13684f903621a5428f80e8814f029c48a81250a2204fc136818702f214ec060413f827e07ec34a890e81d303a40b441fb81d2011c13684f90a4606c40fd413f827e1b7c0b34125824a09b20fdc05302d104fe136852300a6011c27c80e9036204fc0b4c1fb2191059e0538914827f03a40298cc281d3011c13681f703e613e40d88395072621dc41e842711f614740538915217e20ec45d8137018a087436f890f0c361a543fd83a2814f014c023826d09f206c416088ba80a703a402980a7053a21da053c2f10a76061c053405386f6014c369826d008e07cc0fb8877107a14ec35240a784da08c4213812480a70bc402986d302ce03a41bd85930bc205a409f866d04da011c43b88fb119607cc053416781d2011c136816703ee07cc17886d3003e164c2f0864d0a6e20c418e8d1a82cf0bc4369826d008e03a400f84d3229e180c47187bd115503a648a86d904d9014e13685450aca158c369804709f20e3c1c9805306c203a44798167221e17d430288ab05d2238a0b3c04704da13e4324806b1186059c3dd8d6c80a709b429f85450aca158c369804709f206c41ca83910726243c34a86d704be1d4c48a80f90dfe110c30986c50bc213742698537046211f4029847e85e309b436d890e85d30bc420c42d39f8e405c03982b8814f09b428e83950722029a12fc04703620e541c9825e843b14941ca839107260c9c059866d0c260ba4249420b86c21b7c2ae41ef86fe1a0436841d58c360dc48834167808e0e3c1ca810308e1011e10e80471205044e29c808103dd029e0a0880f203e124a051c1870461011e42b80a70a421a5c0518047022623dc27984b5094e210447e803710f606cc0fd87b10c2e0e8a089c0a70a421a5c05188f30462052443b81b30a323ebc055838f072a0e4c279874d0f4a3ec420d88e2814f245402380a3121e0eec11840a3808e243c0238113014643fc41e84b911b6059c0fa915d014e21da0b3d0ff107a12e446d83670d2e0e3c1c8915d1f3a155405380ab10ee059c74583c9020d059e1ca8479075a1ff447185f509ea195a0b1c0a722b9044e48788fb095e0eba051c0a321fe243a051c513107a12bc487891502f223ea023c113008e049428984f70d2a06dc1ca83931f5e202441e84b9095e245446d88fb0d36117c053853709de21dc05181b30a4607d402f871b07921cdc868902902ce232a092c83d096a23ca060c831095e21c2023c04702260ad40ea85450a8213dc2fd8124813f0e040b140478182044c169841508ca08c4023809f122a230c408835510ee148c8c4409f88ca046421a8ff30735011e0898465046212cc169841509ee1a541c7839507260cd41b18e0d013e02ac1a680471946082c3a64047808e41aa1a6c4f7071e0e4c1a643358d421842169c2b503ab08c448a881103aa082e291887683ab204447984f70d2a0e3c1ca839310ee238c0d985171cd21d3440488c30f72082a089c11303a908c647d84a711e5075647d8231094e030208dc1d502360cdc19a80bb016e0e22118c4af1079030615a88f2817f1ffc05f85170181082e07c864b08e10306060810b05a504961c78395072610643c1881b04621aa2089c113056a044c47980370249027e8b98155023238347e781a5013e023c46d4125868a082c36b852109ee1a541ca83930e9a04921a2c1191f9e3834083815901160692105c1b310ed049640986771185044e41e84b511e6044c43b85390255044e36b852109ee1a541ca8393036607d43a687d70a8d029e29c845f022604941a280a70102008c1e4820a868b14e422f8513036e07a47b7832b01020d1488f403782aa45c48b9833f066a0f0401b8f5f0176135407b83488783045c0858348877714640bc43afa1fe20f214ec29d1175052629c866f06f23e748ae814903d50e8e1c883930a3e110a1ccc46302be044440241578a6e003a0a6c14d02ae041a1c4cbfb0692026c0f34385816e0d2404d8806862b0d2418a434d8f4a106a169c1d7066a0d240f3832b02a20b4c04d434981a2033c01141af84d60df428981e71ede057426f8107035e0c02135c0d104d50cee1a380a8830f14440c3432f8a76003a180c05f0dd9) (ReplayFast.packedGroup 6 0x26d409189810c36087c23f4049807a01244a4852312d212361298371081a186c2ad43898c360762024c03d0fe200f42a5861910521fe41c483c3126d00f610084bd0292150c2508043040212f42a1866f018a0de429c81eb02be04ac8bd806f0246041c1a4862722da3ebc28f9005007a012426a861b218e3ef43fa8389032a12e425a848d1be2377c6e9854516f5150e36c85428a8b089437344bd808612f40fa8a7a897b1b6425e4131a2ba1a641af81b706ee08240dd8130897b010c0fa854b0c3220a43fc8389148908060218201097a15143f8861b0a3e19bc06290c71f7a1fd41c489688a8b010c25e82010fe2150e33780c501d112f610084bd0db2080425e85430786247a2a1c1f3128a08060fb8a3303ee07d44e2866f018a1b6410045418db228ca29fc1f713ed145e11282111d9113c60f9893089db07d44e244e384a6084403044db8f2612fe30080b1024912f649981f312910fae4a281f3125d08060748a32830f07d40fb89c480870804594820107d625c402181790a3214dc0c384bc8087010c1008470889f1b6436d8b4287d7010c10083b38db22d02100c0430a860ecc10080430da60eac25f84da84030fac5dc83b309c614dc0bc81870a32080450f84b5125d080622784e3008608041d944db86421932100c6d3075212fc29b837b0ce219b41d58aef12ca0dac10044bf8a6e0dec338868302f2136c36283610d3211cc31e85f1097e443a227c4e30a6e113c02144e387660d841f580430da6138c53d837922f60e34190878f07e5138e0ed84ec8767010c1d986db176d131609b910a87670fac02186d3094213141e984c10db60ecc267c1231e61131602183eb094214dc227c6d30d8a184c22744c18db62c32250c6db17b508065228ae918560802227c52311c111061128a8887d71b6402143cf8c3e3a8a0b1c3730d2e3d82021c04316520fac021844109e20f3c0ed8bb902c605e421c43cf898a13c4263861b079e299c0bc90128883010c4cb804307d610d4220844f0a722ee425a8bb7030e2e9a227c3eb008629942608a668883127c57e43eb80862ca41ce84f909ee16dc0b18999127a0524495416389ee13e42508a63176e0fac0b18a1a87670ea4518419192ca012e25a8b008087133c021860d03220ecc1bc85390cde033c0f580db01aa020455f804b22d90ece805864709fe0384750419180861834267819109c60de429c866f22f6033c0f580db01aa035c0408ea7157e11041d9844e8a273ef423f44e394f227142fd851f00f5133e0e084f50a46151c3ec8f690086126e59f879315b9070629184f50382151a217ca5f097225120c8c4e3008614f437284cf0bc6409421783e7032110be22f85370d0e113421781050935119e1bd831908ce30c4816419188ae064227fc5fb0bfe291a242c48512e1138e29e845d88ae3a9a021c043098213d422e839d09c51176242845c89c7228c22e40438982010c27a851f0a8e1f5c39884e309da29347b88b4089db13d42bb80c714f5010e251804289cf431c30b861b12e9010e260862709ea010c75184e38c36135c26ec4291681135e30b8a4e8087189c34c81b906f214e4751866f03d6033c04084d70a22117c1d984ef2302104c2f68043157d135e30b83f28883452c1c58440899f40848668990898314dc36f837b0ce219fc0bc84db0d8a17240c383610d3211cc31e85650be2443c33384bf869e0ac432644bd896a2cb450f83a91601128e06d866e894312e45c742f38daa3e9a074c37301d1015636d805483170bcc60f4171831605c224fc51f225908261bb8208856f121c15b4497875a205212dc69504b50cc618783308927031401a4491896a287a1ccc925042a25ca1a0c61b07110cae1b2865b09810c5604081ea843f3f6c33b41d986b21f1a091c5390732048c05d80b7069202040f441238a720e64091831501020d240ec412386c6048c0e841d99ede0d040ac832a808b087c024804503b1044e8a5811283230e2c0c8448f86ee23b2013c5370756009a179c14722660bcc250416589ea15da089c16518da044a246d1032075121625c8b2288ff147c863447d8db62e8223cc6db136111de25a8ba688e7189c03f916688e31b6c59f446f9f6e1304288917888db1b6c5e244698db62b32233c6870ad109760a38c1f02b60972231c69b0ca111764d9857712e1113e4a984b51579113629b8c16822705946128112888f173c321406d80d201b486842e5800608fe1728de3047e3be2172c2491bb1019663a8065048a30e2032ce6b047a39e2031c06300ca09141258ec8840f081c1728de9048e3bfa222c003088a092c11e8f00888b3c541208ef880cb019477541919d3e3a0c1228e7682e305c46d881911b7911067418dc1048639da0ddc1bb0e9510e627b84f513310fa61f483e31bd910d60e08f628863144430e43f78cbe0fda217c45f093601dc850442b99fa169c68b43e189e6287a1edc3db14f10b460aa853905a241fa1ecce991d3e0f641f08e8d00823702210c3b30809106e020804b03491066025813287ff37dc6fd862b1bf10ff67a987fc87f725c41fcc4b516590b96172820687ef0ed488d415989ae02a20a7c159029d0fce4d984b5178d0fc60ac849d00da06921f5c4f309ea2e9a1f3d0e522a61ce21efc40d08ce10621edca6b0c9629520a7c14f0045))) (q (q (ReplayFast.packedGroup 6 0x14298850d1cc602ac2b0845f024e13bc20583988ac314042b083a1102e25922bec529091a12644d885270a1a4202293c5010a4e1fcc409881b0e621e0c87b85888ac324fc2be895e8a5314c417c452786b60d6449142dd88fe26ac19582dd132e0c8c2f3860d0932142c4ba86270c36036c7a1450b8bce1b843bd43238a62142c37184a30aa10b764cb832305ba12643068423087e1b8403f85651fda41142a9845503960ee440585611e5d0c8e31782dd929225a42c0897481cf185c07382dd0646419a16ec6b70fe60bcc4098fbd05b9123636a89b088ff14a44d5848d057a265c4d889710daa11fa073c61701ce25ca246c529132e26944b2894512e2149c246457d8c2e24421ccc5010932107c3c1881b1b760e62294c9ab0a5226cc2f383791cea06e434d8423087e1b842e48557014a44ac03f868f0aca0bdc10480d70436314464489528a5326ac4cb857f0a521a543508501134a26cc4b28945125e126421180b1202a195c30987a508b63ef44cf85830a0e264422a87808a5315f429489488aff3ea42bf899b0a5326a44b48529091a25d22c7c0c518f9161629785848b1b18644754589926e247c05890148b0f14bc12985858c3e0f022c1c525081a243218ac53906291606296848c8ab71b7c2ad457f823e3ea44a4457d8c5e26c21f7c35b07dd0d8e1b187d50222041c0eb457b8b021ae22bcc0b119221ae22b9c75b1f8515c628185ff01621ae47a79014865726ac4cb832b023e15c44b6893d131e25722b8c945018f031c4b843e59e560f946fb456b9366269415b89868ac30e844cf453f8ca6172a273c4090b8a1002078c37301e10cae1958970897f2564112894a865725941d4892e85bb24e42f380c50a56139a073c40d05b9001e073800684cb12fc12c40878bfa11ec83b826480d71a6c1b288490dbe164c18c83270be21a14043806b0656168c5f243fd8a2203b632e8d4c80bf14647ce805f04d602dc0988e5b014203b41fe418786b217f47b540f18c32445a042c4af007a2eb429f80f1007a153404240f1810a061c29f80f10da6156e1bd8c7f0131061e0c384af007a2c0c3de8a248a7f00f407884af035d0c0636d8a30835f1b6c5e84085807a03c4257839a80bf09ac0d780cf010a0c0402f83370176041c05a90d6899f0844186c2251cc904ae06a8f9c81e303c426784af007a0c3429d81f7144a04ac7fb44cf81e200f4257853e897f029426740f1895e03c418684bf0dbe1e3c01e9022897f00f425f8559824e408a25fc51f07ea1f643958f6916061ae43c98a2681e312fc07845558a7604ac811454f8bf62c3225fc30d013212bc25f409986be0dec0db869b0dbe44048ae8f9d0c9a026431e8e5b0bc20d3c1769138897f00f428f84bf07e9153629d838100de42fc41d81b90d360d842c9864d014a15ea078c03d095e147c07883f48a8b0c9c87980b28a873f9442a44cf9a3621521d1c129022a02d41a482b8872b02d485f40f18fb21cac0788a248463172411840758ae215a403a816a861b133c186803d095e2c142ff8b3707460d0432387f701562422186c4af007a0e5486d830d16fd0e56257803d099e150c0fa854504d6012429e83948a8b12bc5384543807a12bc27a857715b217fc3ed44cf895e00f45e9803d099e148427a8577144a028c56c453f83ea29c2289c09d181e27b2267c1f7144912fe3ec8f6917a21e4c58144bd9ed211ea250c6d914f511de36c8b0e87cf1b64250430d8bfe0c321cccb6b0f262ba21c4c42916d9040651e8211148901261af86470aaa041a021c35b231100f60808997008600f429b80490256040423b430f8c360152024c101132e040402440438202010c50d81f7132d087e28f840d0f21040601e8537043e0404187812b07f50c3e080803d0086087c0dc917b0cde007c238853f12e624941cc84bf12a9040601e821f037245ec337801f061e133c369810108fe26c2080c03d043e06e48bd866f003e03140808b0d04562e22080c03d043e06e48bd866f003e14dc1878123099e1b4c095838915de2ba40808b00803f0dec29b869b06c21b7c326801f0ce244bc0528321206e443a187c21f008645ec33780c5061e11e41f389890456259a1f3c38912460f9c10a447f87122592187c1f7061e28444f5822b86d6147c206861b04550f9e30d851310250c3e4f4861b0db6076210fc043043e25c40fa8a4c843f087c4a2821f0a4612344b2421f807a010c0fb81f5043e05e428c89c4843f010c0fa8a79007a010c0fa83d3043e0f9c2fd8a3d0c1a296c112830f1dfa119e1c58f0e889b0dac89b421f8d0e1134233844d0c2607d41e98a5506aa1f1a01ec03d132e010c0fb821f007a11fc0a48a1a88ff010c0fb821f22f600f429e8a1b02461b9419090ee8783032c01a421f843e00f44cb421f807a012602181f514c500f6021803d009225d40fb81f513f6293c0a481230a7245ec5a18b1702562c8436d81011661012601e80430db201248bd866f018a087c100896a843f19bc062917b0a721b640fb821f02561b642908617218e1bfc4148d59096a2c6a10fc9ed04030dbc7424049808600f4024893903e624941008f9d015625542ff86d921ee40448be4201807a012449c86d912e625548a3847a8093010c0fa8a4d007b080401e8049029219bc1e080c501d214e409589a10292) (ReplayFast.packedGroup 6 0x93c6ee40679e0e090c6ff40318062019c124824b1bfd019e6f3824d1e3500c67678ee9049e3742005c00117ba18341c5802500163b8c736806706f6374462885670ac6159431285e117221a3c17b831d1cba05fc073400b80020e2c0128363070e2f74306800b1db2019a012c36303fe009410881e916122bec56d819b006500965a9837f14a5002e002837b0d36009411c8031043608642b185650016189412c82ed0bc108e634d9133047217842f8905e804b001434d8c2f004a45a410d82190ace1594005800d12390d8e5438ab714761604545434187d20f9216dcf1b1bce091c77e42b19c6606146d841e98afa290a049c07702d50236049808d0045066e52180cb15b505a606a883a829305bc83c40f78c4a150a06cc09b09aa134c0f581e9067e03441a480d901ed04c669481a2825b08847e5410f8516043c86b411181962a2a014c0fb0ac1007e1b9915a80032c1c59c811100020c7c3268da304a6007c0008111063e193464b916117ae2e0c5638a2b0d2e11340d883570ece1db43b586ef0e7a20a41968bcb084e29cc29786c105b6032c3f3401f96722c1c00083611b2e1b4c088831f06ee05a432682531b4600a40008111063e007a088cb0716720d84088838b1c32000418e812d0c4e368c5638b6504a60d441088ce519d226dc5c1412d86c204441c58e190706000418e855b03923b2c098812d168e294c1bf836b0a4e2d4c0ab8b5e825b30bc30d821106a2094c6f08a5906e2094c1cc80cb0d6604b4838413194762a7c1b685270b022b040ab8ab6825b15cc3b341119672193400f8111160e368c3138b6517062b1c39d830b1a590446583864d1b4600041b08d970da6007c59c825304aa00a629583c114e5007e3268bd6800300a4000801f025a044428a837903720d8434c81310716006e8a7855d0c060ac41a783cd04b219bc00d88068263368c1bc8361071a1b4c5eb8ac7160e2ce45c1844d1ee6303a088c12d0222000400f8da3158e28ac5838b3917062ec42268759045904b6000801f00520de41b08699050a212418c83fd071a12dc36981e50262145447f812d08a210ea098cb0717ae0d0459c4111800200a428c915f0292049c8ae8f9d00be0d8c08882ad01a2201c03b8c33096e04ae0708400813302644a840018002465c014864f1f3a0384095855b0262189c6d18503187a3c62096cfb106320a141bb80bd19ce352409687a3002a066a098c02900020c6414283fd232e3e74095813101c2385c53987c11671140e51d87c11515077e18c828520d2177486c85c30ad100a60148b0681430db4293402980523ec428a836100024454050801f0c4e26ac5b28da30a2a0d841a88b39158e28ac1298311042203f4768838b1f8a1aca050cfb1232d026651d81f113a900a658380990b22189c4d585950052028458989f5163a2c9c54580fd0162164a050cda30a0500a604c85911b460de40dc83610d3205248ae8f9d008a00a41a78e5b01420c843fe85650ada077c2ee823501c203742048c89155a2b2c55b8a9f0a362b022cacda300be2ce4281c3610a060d043698e1916ca2b1c5d88a2b042202c42688e1a868314ac38e88290ff20d045d84503945e140c5da459194e6164458345938bfe1d722c8cb390b022ec22b8c16310490e6658e858116e902664d580010ab6007c2af83990132292c53085038bfe1066116850301621d843c29014873307c44fa839914310d9e2ab8002845b0d5c8a2411386ae17fc058838f1f7e4422035c45f08c500060008b06803f06e42a6883b22f6007a000c367045a0de4035842703920c7c0b4800080d708b41b3837900d6106400081130c4e2e0c6d18e7d17de2ce221bcb3d170e0894565441986ce08b41bc83650d322124142831900be09ac1c683fd03ca15c428a88ff13560a9c0ae8c86854f03ec21d843d01c641640b8406b83721534035801f107508b61b3822d084e0de40e4800122ea054c7bc831d0256036c06b80d50346134c26f81990ae201c421b828b083107260e4883a845b08b428a8367065e189c5b28361222a2f5c30b8ee51cdd08b61b382a70ae208b40a4800180022f5a153c36700be15c20b0c16102ba03ea000c68d054e00022c4c45110190d9e583836714e515c65d885711455026604c89c28aff197467e457d842228ea2abc2210e3210f2072c09708a203920f7c55703dd15861d3843b076e104401145278196186c7fa911920e10d9e4c78b38808b0d9c28c91130089146e19687b30b050b461689172860f43b418343259fb2040c6a842e18eea0b8212fc10d0345095e1be8070846306e441d8381064e02cc431823084ab3de48ba851b0925089e280914883cb1ab466840eb9ef245d428d80c522dd00ce30d840d0bf6140434a81b30a5a0dc486384590f621edc192825504ae1dfc7b4871b0e7e1c0c80a90e919aa079413b80330b22190407582270452097a286c38f1fb636ea11dc777047513460708002891b022c011447f8a760e046c043998b02279a1bfcae70b022c4a195c0cb071d0c8e1bf9007205a30c4368410d821a047401142058a323e0487f910111b21342101c203040a1b2a16ec673130d039e16e847f13560cac4cb85e7018a0c8c0ed848d0a56039a195c99705ba26ac23f832b0a521264306848d0afa11540e589b10a4e123422a80390932)) (q (ReplayFast.packedGroup 6 0x109c18f838d01b21b94016905481b30de4313807102ce0c7c1ae838d0da6109c06c853d0a421a3437282d9069a129c0168b7906e61af4414876b05a606c430f8f231e220b3c11282ef150500b6090865d1a760b240168e04869b0dcc33983430bea129c69d8b7885b31a341b985210c4e05ec35f88290ed60a9c16c8f231e222dfc0d882cf044a0bbc54242d983620dcc29086bf10521dac581835704a608dc13a82d916fd097e18f8807019e034406b825e85a7278c31189d0854f0b4c4f241918db20b7a0aec4a7143d006e0c8801b069a24bc1a68a33010a0d341bc835d06fa145430f8c0f10521dac4f48387018a201c7b784df07220a1418c826b02ba35341c683fd0d5a0a9a1c8c61f181e20a43b589e9070e03143378373095e0b4a1c3c37320e10df61bc835d0a7a1b94313838d0632187c1be868d144a3d741bfc673141d0df62518f4a85a70b4c7f3436386b227a21a6c1230ab10a4e1b982de8323064400dc3e706ca1a6436981b906f20e343f88319010a145400d419185260d340c842fb881a0bea0c8c9b30c3e147c1b1902303220d9e337825309250d8e69d85f50f9d0d360fb84f9073a02140fb851f09f2151c3ec872b161e0d5c01081c701f22f1c313865d1a76186c751842d09010bee8c1848908850a4e14989b30c3e303c4128f6905f50c5e2758ccc85f70de41ae853d0dca189c1c6831902ce3c4c25f847b13610a4e0fb853d04d31b9413441158a720a4c3378129022a0d2217bc0850fe10bb625784a713410b9e2538b5a85cb2d142268a9485c302144be42df8a4218642ff8f9885b70c3c4ab42b796822ccc15b8b1e8547127c4aa4297965e127c56b42938a2a0a4a14ac45110d101c61be8285063601c2149c65d1a76117c1378fc0852324c4187892284f71144068834901f60d32023c513008d09a6313861b1d6d099602388d5142d0426084879281b33e0470680bb016e036212dc4f709f2281a127cb0109662bda126c4f907c108c668d823084870b843b441b58d3606e40da8265069d066e282869506a202c40cd8793102620743658701052908e61b890d2843309fc1b582a283ff143c1734135826a043c07d419b8c0202c41348792825b0d7c76940b399ba098a005c00100163ec4059812d16ce2b9c5018b13153207f45b4418da0f6155a059c0b300163ec4000812d16ce2b9c5018b13153217f43c6881310361d943af87f909860634529883b018a186c3198276831b00040968b6716262b9c059800b1f62280c3c6816190261d940ea412d8166002c7d88001158e2f5459c8b07145604461a982530f1a08442fe90aa8167000405981ff0166368c0058fb10002090c10c8111018a036c06a812d145a2f640d88373049904b6059901c822304441bc8f6f09be134c403866f0002002c0598da30c4e04b422880e1031a381c2ab819b0daa2b240b08bcc83372b2c5e78161842208e2096c11106f23dbc26f84d3100e0004059800b1f62090c0968a2d15922f640d882110e760d9c0b08b84825b0004059800b1f620444121825306a20de47b784df09a6201c6d186950daa2b2c517821103620d9c4db80bd017202d45c340b3801604440f480010da602cc12d819b025a20ec18b802505ca2b2454385fd22462b1a126c219049e2b24108824c849f1414127424d80061c64181411180163ec4000811103fe368c7658243049a090c5ea8c8d0a0a1b545858a770196093a121cc4d167504465b2800b1f62000413d845116720934765861b04862b2451d8a87022214141484243849a0d4c76586d3160e186c108824314ea29742fe84c30bae1d8c31a424384a6186c1b880cb0a5a263c121845903961db426384cd0f0e093c4db844b19ae2e1213dc00b1f62000459c824d06a609ec5848ac914ea094c108837104861d9c3ad82630bea04b4001429186e2093a13dcb390002002c7d8824d1d9629cc30d850506e2032c1278b0684b718f42b18f9a849f17f41299071048e1d9a126ca2d13ce270c4ea83550bfa094c108837104c61d64121424b8ebe206c3c6424984fe0894407814105bd091e1aa86951ed20a5a121c0cb072103c612985fd0d2a03c4148825b227509062fe914884730f1476d40f18d2a44a41498d0d04c501461d39009076a0142005c001001603c45438ac915322adc5458acb06a20762078c00b000203c45848ae715f62b6c585835503b314ac17940f18472002c000860d17ba07641208b6716a62c4c5b4835901e21e4a120c00117ba183410886e51de5076610d8f931b46076211ecef307163b3a11cc00b000218345ee86271b46076477681ff042208665378b0883ff09ec5b341d99dc63b647258f4d1c06091c7854031801a00240b9400b83fe002c0f4802502d242fc000860d17ba20ec0ec80311dc60efc89141d997ba18345648a87156e2a2c30d8e1f03b202c436990ef13a900c60bf803117da158c10d41ff8336002a0f4c0db1075066e85f838103721a6c1c5838710760c9c05980a505f5009606b883a801700041b1800b1db2038c01280028307060c0cd824b047a3c1a0cdcee9048a3b120c1cf1b1d9e090477e400b83363b8c00580010c1a2f7489185c717da3b8c0008bdd0c1a00947678dd11cba060c0d580e68337002c0008bdd0c1a2b1c018821b0432158c00490ed02ff0b6c033c067048a) (ReplayFast.packedGroup 6 0x54404741ef9f9e046470680b70176041c0a7808b034502e614e85f70bf209b2010c035004207cc0fa803d1f6224ba010c035013e02e4010810d931e11da010c6d3007a3ec41bd8537001e2e4423c8473081e17ac36687370e560434010846d09720a5423e410d818228c2010c021098102e605c80c1021a07964c78b0c821b00f4086857f0b6e2aea086c5b707e502e601e8fb1007a14dc0078371011e117c28780b9021a032c27b852303c61cdc1f789e8821b02e406583710a46078c25e8736817300f429b800f086a13e44c789ea811f288421a4035813e006c0f2810d14c639a418f835d0a7a094401a86e5229a365c19f83690a7a1b9425086270c3607bc0478a790c36097c13784ba811f3c943248be30ace158c34582351eba3c4c16a8a5a806b094430d851f0862128401a81cb096629aa01ac31f1f9e1f8c08e808f017203940628a4504a600d453d427b8df611ea137cf8f0e8d09a6048848c83df07bc4dc425f861e2922086ca6304a2128429e82691cd210c4086825109420c7c52289c506ae097c250839d0291097e3f180f9038a071a128c31f0c9a097c53c415186f64534090825102a1097e1878a4483cb006c0f24255928e07dc4e341e583ca437412a41e583ca291212ac03d04573ec44e241e583ca127c53c4209893e251a0f7c30f138d079601e900b0afe10ba0dac253066a11ea0cbca7d149213244e4415f974e12cc5c741518a6e1a6c7e7845f0a1e04847e483f103fe00a40de826e82932f1c2598ba2822b13e427985b71445043627c84f3137d03ee048802281ef17f41ac858c8067032c019409f80962c5202dc7e3012e03e426281aa8097012c00d809f0d420c7c02d8a4d03e627dc7d88119056a45b42388b29165a02ac56e881707421f8c0e5405b813e006c5268add0a4644b2003c05b000e071a04fc04b00362cfc8b0809f01b329340f989f6813f293459f805522c227dc5a0808189f210a202ac37b0dbe4532025c05512e211c41d980850a2a05e40254055803625c40428fb100aa01c60fa81f7137501560428fb1149a27dc27c84dd010a3ec44fb848507f6012c287817908562cfa00dc01b00aa2c540388427063e097c88e80810d1a189c5998a8d16822c7c30b8673032e038c7a4408184be054418f883b004a033c08681ac80ab006c58a802b01ee020404f89750c2e255402a8972813f005c1bc853d0dca27dc1ae838d063211c40dc81f7198a0adc29c83f901b2128c0f5806f0a1e33c40af840f0c1200a2040c97115ba005c07b89f703ee13e423881c5002e03dc4fb835703ee13e441d837906ba06e401090cb038e0a5c05580f90a1e020404f828519b60c5c1e681e908750206287883b019e14ec34d81b919e2020420783b71f8234440f483a681ef25c400b89f703ee0fe4197835d1a761e3c07b82b7050a0c640f240f78d3206e408a404b895e2cca015c08512e1006e00d802b009603ec23f86df107603145f480f716ae2d2c1158aea81f700ac00d853b001e2dac07bc30f15d102f629d83811076114413d83b10806165c62b404b80360b84015853b001e3ec441d80cf018a42fc00d81b5009607bc12a850f01ee02d405e83b7042e03ec2578b6281f707dc27c851f041201ec205886c81ef143c85f853b07021a6c0a487cb01f6103c07b856f1ad109560f784b515c60c3c5ae404b803600ac29d800f1076031434d81ef0096085e36d8b6a80973ec40da84f9037207dc0258cf10816082628f861b1ec61ebc224404b9f62012a0f7c2db12fd03ee29d83810d36143c85b87ca8057006c5b681ef0036013c0158ae9181e20a43b5861f06e6094c16f825505c900ae00d804f003607bc607882510523da43b5821715d214841bc801d0f9e082406285f506c214544038f6f229e00ac0a5815109be03ec21e843b01ca4214128c38b01c606b210bcfb114090826290842706f21e3400e87cf16c603142fa84a7095a201c7b78b5d169e052c0a884d308a200a20f7c01b009e07bc7d8808512f2147c4c0883f12ad07be5b6820903de12bc4be42098cde031460788290ed6007457441ef92f6280427c81f70aed06d64ef830f140d013e36c8b6c809b0d64574401b80360e0429d804f00e245c441d90bf00de1ed4067809b021a024418f864d02d207a402981b5009a0b246e78c890b4a315a026c217009a315c201854915ee0c3c5d0405380a6235c42a41b595120c3c566405193d20c3c518404f809e006a016c53b070230fc0168854809f20ec06790bf0a761a6c0dc804f036a0d742a6809f08f20a1418c820903de077c05a8d450646094412c85f302d200940f483cd0d0a014c2b28fb9074601444018e43080e1524107898d132601844ad41b5809e14ec01e800f136204a61878964809f20ec06790bf0a760e0434d81b9009e02141ae800f013e0a1418c8209016a0c5c6a2832304b207a41e6856502d240247dc409f9076033c1c0853b00de42fc0b781b5013e0a7c670404f9076033c1c0853b00de42fc34d81b9007a057c18a80fb06ba0abc2878cf108be04a41db831709060acc012804e855f00f429d800f0246012c25a846c8097288424881f71ec61f64395804b178a07dc0108b0c80970c3c025408181020ae4230834881b3143c678845f0cbe0ed447f82af090500b662a90f0803714f400d837906ba)))) (q (q (q (ReplayFast.packedGroup 6 0x1aa432485f50b1217f42568ad2808f121c27b8047104a3da435486a70bea19242c484ad13dd008e2878f7922ea09ac0a984df019e04d4087818d004601e404884ca817b00dc05e80c317a2043629c815508be127483f806f088e33f2061c0bd167e006c05f8bdb14622e240d883730d2e09fc04e88251bb62c3205ec0bd004200dc00d80bf021a030c1b9842702f61d1c41288290ed60a9c0d88b7f02c62c0a061c627084e0d840bd8b81160a196456281670436030a086c021006e189c00d80bf090e1a3408683610cb2059c10d815106e6147430c871d10521dac3fc8aef154208447f386391dee000c1c580e3048a372a0a8c1510362027441281630ce618642208f1082a319cc30c8da11e221aac0a8410d804200dc313801b06c219640b3821b17160426587861b01862b3a05ec0bd084e2cca05ec627090e1a345a08b1f0ce6185c2568f4908a22c8a02bc37f00ae185c77a406f88be0b4201bc0bd006e42fc0a583810a7601bc41d8349020e045c8b64037817a02fc01b81e3165a069c5d38b0102122f1201bc0bd003600dc0f0810d03c6129c0bb41e3817a00dc82a410d806e04320f0c0bd034f45748c28f9d02160e1208cc02115d1011e023851313e503ae2798f62817b02f40758811034e046400d8ba703622fa40e48bc5053e2cb45bc81b584a60dac0cd4119834e03ac5f480bd142a278c4f881191411069e075801b102202f40d384a7175a07245e883a5053d069e075881117d202f425389f31416285c4f2811986d6094c41d80c5043d03b62b88c0e817b109c08c80eb039203b405e8bbf061e2bfa05ec0ed217e20ec067809b0122109c029814b095a02f45c940eda17e20ec067809b0122109c029814b094e02f40e940eb81d603b20bbc3c917a103ae213851f023206c400d80eb02ee2f1c38e8825053e058c5bc41778a3e0d4c0d884a720aa0a7c3a18b7e8233109c596810d894e2cca076c427055d03ae8ba831d02a6035c0d540c384220894763405b84a603aa02bc9dd04222732025c28f01d90086147802101d900d61ac805680430a3c00d803500960c7c1478021090e12b48308f7b012e072a025c28f01da0c7c0258119036a45b2025c28f009600d4086828f01da076c18f805b0cba34ec24580c280b700d48b081f300b50576147802080ab185c0f64035851e00d402a81210042121c00d835d063e06b40d3808b050e431469440c3982605dc14a405580aa0a3c0108487006a0c7c15784ad094e04643f18b9280b70a3c0ae802080ab0a3c01084870036418414780210a3a012c01a837100aa12b42538bc517260c7c02d4055851e008401a81e3063607841b2848700960154061905483c70a3c0108487003600d402a829a83c30a3c14e8020800f204c40e8f670e0207847b386950366078c1018006856f129c5e842af82ba289214fcb03053b129c580429ba0aa41842538c4916f10a5e1f787d8852b10c40908d3b0cba068c16480311c0900d6147803484df0bb41d7426d81f204fa12fc6db1711094627384090bba16642cb880c845b33f415f8d168413082449b422b89f213d449541ef8a7e194c31085e4838f0d1c19c8d44832f0b744d9413f86ae13e40e3405380ee014a076c021003600d4076813f03e624bc2438558827f2514076c1f5010a07dc11540358042065c07687f1006a11e2076c021003608b40f7831906ee0d7429e8d2f06320a141ae848704a2197469d82c7058a168c09f80ed0c16162c2ba868884a3121c81141ef832e0084116839703de027c0cb801b0d9a2512116c01b0042065c1168945130e31244d9422d804200d40cb8021003625144c3880f03df3d9c3eb81ee806b121c01a41ef8a3a151c27b89b083830d742474197895e0082076c319050a143c07641659cb20e2c7284131826207d40f9892c826325040fb89c08043008404f801b02ca29c40fa81f30262065c0e089e5061e289a0e0ce0d063e06d606e90a4832f29c40fa81f302620c7c8b0864d13ca15042c38a28826325844968fb10b022652061c35709f2148c0d986190a9608dc605882504fa04dc39580c30261059600d809f004229c44c78b02806b1b7c01a4115931e279201ac78f2045008604f801b004200d408a81f3082a00f418f81ef0b0227a208ac115082a00f418f81ef148a271405881b514f104565228415007a0c7c32684a1052629ea047c75f045900d60108415007a0c7c04f8035022a1b4c04781ef229a0dec2a086db0db20ea4588408f811e105401e91610a8215ec23b4115813e00d40e08020806b008400d80350942023e20a803d0da61b3a01ac021013e006c01a808f022a05940cb4115882a00f418f837b0a6e0a6c53c8d5d0c1a17ec75080e101c6384c1608efb146d023e20a803d063e193427a857714f500d60108415068a00f2010c09f006a008404781f304a21b4c8a6837b022a39a42a0425183e6094412f83451435097e73481f313d239a40f98587146509460f9831f04a207bc50d42519cd20c7c326810d83e60142047c021006a027c086808e82a308944e541158db22ee2086c6d3229a0dec086408f804200d404f8151022a023c18f81ef04a1023e29e808f08be04843728fc9076e1fb2047c31f03de023a08ac15108620c7c0f781150869054618f81ef02a21934128cecd0869054618f81ef0c9a) (ReplayFast.packedGroup 6 0x9c58080a31f62022c05980830a4606cc01384f3161a2bf434a86770bf6204c40d878307bd022e01380a30116093a059c0270231028e01380830232148c27980a30e1a07cc04e40a3804e27a2041c023004e2912032c61b09ad015e5668211006f175c7354027804e008401b8fb100ca022c308805701462d6a02bc021063a0c247d8860d094e015c04185fd0c960e2c7ac4083825a3ec43068bb7159a17fc05940578c1a00840e18a9b16c2027c5a4818b044a119a01bc065012e009c7d88021011600dc041812d00ae028e5d38b2d157a138c5e240578c1a070c1738a9701462d6201bc0271f620084032808b0c1a184404b8023094e020c09680c306a203ac12e80fb0366015c1b880370bfa192c0788f1e806f2edc01b8acc80af015c54685fd224503ee0818a7881d70d44308906117a22ccc56181b305120dc4078813c818718340e18a9b16c2028e12e91228107019404b81ab004e0d7c7d8802101163fec011853d0dca365c096911d010628f45468acf01ee2b32045cfb1040a0e2c8ae810b1f3a041c1568097035601dc0954065804e3ec4011802102be17fc03286110c1a022c5ad80a3061204b455e80b3842208f2051c0210046009c7d8815f0bfe0194308860d0116028c0e980b3025a178c12e8183157902ce0af85ff029206743e78b2c811712cc0e58ba1169a192c7574065804e3ec4010804522ba46147ce82050216041c2f1808b07160192051c4ad1725019605b81ab029a44740a78c891555015e5478b2b006f17fc8914027806e009c02b8a1f03e6127c5e24057804e00dc2918057016607cc032831d024a030c29b800f014604d2061c027178d0196059803700ae193403280970fd6030c0ad83750bd101961b0864d006e02cc0f980270a46015c010814906ea030c04880eb00ca028c28a815e81d707cc1bb814501f204cc09f828b180e1ca2061c1f30a4606b40d580f9026e0bf409f4065983e178c88a8065157902ce50f8027806e015c0a9802309e612cc01380b302f628c4075831d018503ae3f5815b018502ce509811b1741009e01b8153004e1c3439587d903e603aa013c02302a6015c01b84b301660d8401080fb1466441436f8e19004e043a07dc523036603ec18e8a0f13ae1cec4fb40fb86a21fac4fb815b046e09fc50740b389e6284c0e58176806f00dc0a98023016629e201bc02314d600dc0d8805702a6008c01084b314be05543268a7b0a4203ea0aac4b314be0d44184831d14b6040413f832514c611447ef800281f70d443f58a4d02b608dc13f8a5a80af058c02b80fb02aa0aba07dc2b71789015e0b1852302a6008c12682af03e605ec5de80a301f612b45c9845100ae1b7c753405783e6415414d8057063a1ca413687e282f707cc0bbc1c50e19058e011906082a7008c0108a5502a628140aac1f3093d054e010802314aa148c0a9824d140a2dac0f980a316aa14540bc838882a700841738b608207040453585fd0c963bba059c35909ee2714080847b14d617f408188190c961dc415480b281870d443358a0f13ae030c7cb86a6826b28545b98ab5026a2c920a8c35116ee286c55c8ba704fe07cc1088fba8193032404f413583e6089417440c9940a03245aa412583e6020208dc1cb1b71043e50789d70a2e27da086ca5b147a04046178a4d044a3b22061c3510422030a07dc4a7174d03b62fe8bba81870c2c15240bf9e7e3cac20b8e1c817b175c13d409d8e56432200cc601024a0062016c1bd0059026e27c802115d62b947b1845f052d01be0118a4480af3d9c39882e31a81014e011802114a900de01189c4805b143c277841103fd008e0118037005a01bc5818b33061e07245e8402d804600dc02981c9005a015c02dc4ad15ed015e18784ad1741014e01b802300ae00b685f883b019e026c048806f00a62fa4016842080af12b4591405180a227da011c09d00ae00dc02d802301da02f2011c037004602740768b7680b7027402d80c2817b136c577409d80ae008c01b806f0236027400d80bf01f602f459940fb83622c145d781b5166d02fe4f2826513e5027602b86a10d2a008c01b811b003609fc1aa810d06de027441288291ed21bfc07d81b10dde043c05f849a821f2ca41298afc821b015c00d80231682030c5dc8b0f06d6094c0d8819a81f7286c3c989e880af015c011803701f603b45bb8aef05262c7a02dc037023627a44fb805b141d03ee02b8037171603b68ba826b02a60c74067810f01f6066202bc023006e01bc02b80ed06de2eb401b806f16060b7c599406fa2e60344067807902aa09c40374057804603b402b809d10521bfc412810d15fa02fc56e410d803613e40d8877f02c62ca420680b10bfe107a02bc0ed006e046c51880370236006c16684870d1a008428883610c4e059c88a815100ad03b65ed801b059a00dc010851106c2189c5a08167222a0422061c037023628ca05fc61f008f147417d4023806e008405f801b004604340238b3317a62dfc05eca25160606c40764047806e0084011810d017a006c05f80c30d1a011c09a8c0f104a3da423d8aee826b1a8429e86730dca189c62d40c3806e02fc010801b004602f40238b8b06aa13dc34a827f06d628cc58781b104a61e2c40f86a90d4e17d43248589095a2e8a023c3551682011c58f8355013a13dc4128f690976)) (q (ReplayFast.packedGroup 6 0x38643268309185e000c0518055131e2bba02ac487010a015454440a3947a296c080830c8007017c05081b106a607cc51e8a4514b6040411282530006332410c80e10fa102864eb89c5141e27a4112827f06a2094c1088cc904e5025e18083d308e207cc04b409b8a8207cc1e840998bc619a204bc46907a6021412f408b8422094c34a836b04fe0c2c89486a3066502161858084810f09fc1858324810b0dc412440739fba381c03981e680c300c420d405f80be3ec42ad82f700be457c369820480bf3ec402f802308f1017e1f38fb10da60d7c1bd8d9708e2453430684c104be04b42348c2f044a1b6c5db8b6b042217fc7624057895e011e0238007025225c2023c007008e26c4024c32f0031011e00389b30a3a121c00c800720463b0c22883ad0c2e011c0cb868d0c4e3d22023c45104d645dc4b887cf0bea4492021c007125d00d60fa90de805707d412a4027a2be0062010c04b010a07cc49340198046001c4cb80070096008c4be80190046001c4d8895312e2138c4b24019800e009c010855b00860064011802b086a25b2015c0070032009c01180c6804f00842ad801903b6001c01181f3125624942c085d08043001c0118997000e0064011802b078616044b44019800e008c4a28007007a011c2aa8047000e008c042803d0a3e006402480270042151c3eb8731181e00d44cd404980be15aa023c0070046011c0424035843a26d2010c96d043a25ca00cc023000e00840428057037e07e43a08fb5003224f449c8937126a094c108804500c2251a00cc007007a155400380230042021c01380490032266c30f895d006a266200cc007004600f40108087004e012428f801901320d540ec826e809325544ba818712e5006600380230042021c28f812d08ca191c02480ab01c2035406e80190136000c403839f039e01dc1ea85e30a91021e7ce805f008a038406e8167064208fc4a94057800e008c0428945008f001c01e8023008e015c0b481e9010e25b44ae830f1331021e3068023010e0a4424c8e1f0162022a043c92512aa25344b980b1010d011e0038023007a025c4b68995008e266a04bc007004600f40158097135225841b98190808b3e7402284d0813702641aa841c8133259c41f89b4803325b44ba89730032255204bc0231366011e0118047125d022e0118964808f008c4cb861f008e303a042c04b003624ea023c82510521bfc023402d805a07fa041c6d501ed00a62878028810313ec219407d8cea0ac203dc3531f7501be490809880d70d740ef405b86ae15e202bc1c90a99014e36d901c8087008c11540278872039a011c1750109001e02b8523004e008c00382b5004201bc0298043043a277a029c06f00ae148c013807b012e008c02d8007056a014c035802113d62bac1fa87d90e5643f407c87e3034a0c7409b85cd15e101ee29e800700a6016c011806f0c1a115c2a78ea080df001c0298afc80b7016c36f8023004e014c29e805d08b901ae27c84f513c1016e02b8023004e0ad400389e909f210a4037405380b6008401380570a46014c27c850f0046001c29e85470fb21cac7b4807d0d420d6c03d82d718d21a9c2fa80ab01f2192469b822101021b94041869f19360c0c581842500d5020e013850f0046014c003809a81033904574407d80a613e40118057000e10a4586805b00ae014c27c80270a1e008c003806f02f210d456c406f800e2c3a02dc02700fa001c02d4057800e01ba011c0070046014c0f98a4480a7001c01382b513d1001e0298027000e015c03e808103e6148c27c85470fb21cac35c912d176d0206013800700fa014c02b805d03e613e429185470fb21cac35c80811771015e02b80270d420ad4028407d812e11441d6825080af009c15a80571462009c02e800680af009c15a8a31004e001c01b802700ae014c01382b5143617fc1ba834280af0ad4519403786c2020a003c5e300a600dc0f9800700ae127c5d0405780a607cc2918027004244b45b580a700ad00de0038027056a275c01382b5006e17f423d881b14261fe446e4037804e0ad45184007800e0dec0298027056a00841b085110c9a1b7c6cb820b02f21a4461785e3006e07cc739807d00ab2a3455080a1158500de087809f140202844fe400780a600dc02a800703e6148c896808115a1001e029805503e600dc013846502ea008429e808b000e08443728e7304421c6483d8f0d1e7634dc75985ff024a03b2003c1f306ae13e42918b4f16a211ec1ba80068117014c02a81f3006e14f42f186e50bae3ab202ac03700a6009c15a802101160d4402a89db041a09044ec4055804e0154029408b940e273c05e89fe806f014c013802106c2144488a808b014607cc2f1803701022b3a01bc1f309f2084401b8429174500de0f980368147022c0f984f90711015615a805481170ad44eb80559466284c2eb805480bb0dec1b085110dbe020c6cb820b02f23edc2c5863d1fca3e8a029c02300ba022c02e8053004e0ad40118a79138a0444526405d80a601741bd8027004600841b085110dbe365c88a810c811728fc1878a388107025c041405d804e014c1a882b5004621cc53d89c5149a14840d882530a96186411b837322de2094414828105061d6c3b5827500ba040451e826104c608a405780ad0171020e32c83ad08a2139c2ee8408804f) (ReplayFast.packedGroup 6 0x660018b38801f000c5e1400797aa000e00c802b000e07dc00d800f0046000c00381f7008e06fc01081b10c2e009c1b7874712e215c44b240278a42000c4b5895906ce260a011c003008e45ec4d2400f803200ac001800703ee011c0df802106a6003c4ba89a912d2186c28f917b0cde094c4c580c50079006e00381bf0069006600c80370d42014200cc0370032006c01189f7144a152c414876b0cde031400e89e88037001c2768003008500660078019006e28d200cc00f004e28ca003c007003600dc00c800300462ccc4fb917b09f2185c5548b1e8047000c02b401b801e012c00c80070036000c313804900b6008c25c8a1308a20f3a024c0490097001c00c8037005614840018c0f10561e240258003008e0dcc26384f9125a19bc30c858e8097000c2a34019809e001c00d801900a901267d88022800f001c5268037000e012c0248373000e003c00180650e1d016e06f870a80930124003c05b013e148c001800700ba13e404e870a80bb00dc02d89f6800f016c001800712e1013e0018007009d016e02e84f900b5017602a80030b6d015601b800f1465013e00789b2809713e44e24049801e29ea013c003004d00ae00180068033000c27c81c50e15003e001802b0092006c04f80070032156c025800f0a6e013c02a802103ea26f2027c04f095e29444c78ae4809f255c4c7893a809300ac0018049005601740ba8023001e14dc027855b095e04c2027c05d004600ac0078537009e156c034805f13e501a6257805d8056017400180070ab60faa02ec04f0056000c003855b123e24944c78922809f00ac027802303ee12bc385832f001e1ca429b8232809f00ac0018049037e000c00383eb0006001c4a28003000e13e402d8970805700ac0ba802300963ec4027801b013e01744de8a0703ea030202ec0231f6201740fb80c114a901760fb825b000610d452b404f809e00ac0118fb100a1013e015870b0e561f6400181f7009e13dc7b1404f8056008c7d88a310e161cac3ec81f709f2000c7b1402b8006001c4b88003000e00ac41d80c50252006c001800712ce25cc1a88253008e269c8bd851f0c3600f44c4402b809e00ac01bc003006d013e02e80690006001c060804e8057000c003802b00e101a60018007054625ca01bcfb1003100ae2e8802b061e00da02ec003000e082202dc0030869013e4c78966808b01a40b5403d84fe0dac22c84cd05e209e2001c00302ba00f4027803d0006016c0ae821712fa01140ab802280b70dec01e86d3229a085c1b08ee70ab6365c502801b185e29540f98a9b007a085c1b086d31c3219a407188f0808b00f40018b60807b016c01e83ed05ee1fc47d883110a8211dc03d84f903ee239402e403d807a0114326405b807a0d84022828f0da6365c04d8c710c9a0e3402e83ed094215041d98369036607cc1a98e19012e11da01ec4690142016c12f808508f200f47d8830109f207dc47284c0810b016c12f830b0115011614780030da60c24022832100f60fb41d58ac280f7016c1b086d300f60bdc3f88fb10a2a150423b855d06a61c2c07e82110c923c8203dc05b0da60eac2ad8099010a008c38580fd0a2a1cb4043820b0ee2192403d40858006269202dc6d307ce0eac05040458da60c740518085084e026c02289d7147a07cc1f681790a2a2a3455c83a91511011602286d30146026c18e8085084e0d841478e1900b612842a0847703660d4c02e836d0766025e13f8211193a0a3c12984cf225208d42fa846e80bb1b645c5405b81460d84369828f1c320e0c022809b063a0214213830902f230bc5c885370a22145430986710cda025c053805b15ba2c7c594805d1659016e02d8b0115de07ec386405b8422094c02d8150814f27dc4f484cf141d025e04b8a4c8137457c1024045863a028c0428427051e026c250847703e6084402285408137028c1b086d3051e38641c1831d010a109c18483bb185e2e4430980d90136025e4e28a5b148a06c47c340858da60d84147800307360dec2ad847f185e386404b809903e6021c0538085099e2b0a053c00316fd028e18e830908d2022c12f40a1800606ba045c27f07ce0dec36984c108fe11c41a883d30366022c0508b910a6e184c338844d0cda090a050c00317a1026e0f980a08133000c5124097800629c2043c003160502160018b3280f70d4410883110555017e08a89c080bb0d441088086806b07dc1f54003800600d425787f0806b12bc02f800300f6121c2a68035010a07cc02e4085895e251203dc003095e11e2038c291124901764b8898f12c900d64fb892f006a27144c789e880ab07dc010403780e240f2015c02b09e20952001c05f0da61b6c36c8003006e365c18e833706c2095c2278a7d1622026c4c7403780061b64369848707ce00dc027878f20a900de00186d916821b4c5678b8b07ce017c2a08037094207cc0424037851e0d845a081670c4e386408440038db61b4c02f80031b2e2fa41b0830107a611c40f981e480071b4c1bd914d0db6017c617847f0006027c5028b4914aa2a6c5b5814103e608941b0864d1c9e067c70c8ae90cd203242f1803705cd000e369847f06f630bc8a6805f012e0d8432683091c32000c58f89f715ba2934546827f028208440f9807b1c9a2cb40cf805d0131000e02f86d308fe025c1b0837b229a))) (q (q (ReplayFast.packedGroup 6 0x46008810105422db41ed8b1516d62d6c27e808315d10046080853516b62dac58a8427051200445aa829909522d32008c011140a06c40808b6b084e0a242f380c516b6116c5b584fd0d2a103429287530dfe0e3a02fc0bd044a017a032c37b0a6e2e4433886130cda08ec226405794f61b5453c403980de00e202ac5fd004d01361aa804c80971a840e1822716a900f689890f680730214046806909920192012c6970d2a015a010c001000e0084012800b051e0222012c02100720152010c02b001600940108026804b0d7441d80cf217e14ec34d8001016a212418c806b03d205a40128259014a0f340e383230aca17cc78b912b1f7240240788066804300f40058011051e008402540558d421b94008805500f627a402f80bd181e20a43b5862300d10156313810900aa032404f808d02ce1f7202ac1090f1a204c398876500aa303c12980df020609d202ac0c11ab2015201cc6d300a600e42a2402180420d7406886d3007208c419340d190760314015878d1026206c3b2875f0ff200642fe861b04ee18cc26140898d42008437281c080fb14bc3a2402f8c32433c6058d09005e209203ccdc5030a3952039c67500fa063c0be8db480a316940e640498c2e2d02023c109222101062998212807b000400340398d2a14ec1c086d30c2a184c34d81db03720eac08380350cde06c41ad8019004e0314052825306d638c413e827f069e0d7401040299a5206b200ec03d0037179c15e80110036007401c8455210214241508627018a1834028861b005214ac5198047177100e6024801d084e039c28586270bce033c07780c5057a004400d860d011201e403983b90d921ad484a80410ac60b2c01c80db07160ffc1ec81891c8a391c3168e4880e7007428585e70022006c25180c50072178c03940798bc6007421380110a16022415e86270bce033c077917b003601e41dc80410ac60b2c30680e7018a00e406d83ff07b20c840c98f16811300742f380db210501e628585e7018a004400d803901b601ce06b834080a3043458780e915f900e65d18a13171e2bdc2958112803b142c2f380c5057a006c29a801d0532004401c40478bfe02c406a8e22803b179c06282bd0022006c00e85af0073011c5e88bd30daa00e2023c525005300a45198bb902262c3a014c37300522edc50d8afd0daa1e5a014c3731d0a1b5408681131461007600d8011057a179c06286d3007200a41bc807300a242c423a801d174612a45e3401d8036004415e85e7018a00e41bc80730c4e39d460780471052114c3b58111003a2bda01ccbd1144a2f4c1b98797160500a6369803906f201cc2f380d1018a0af4008801b0a6a141c03c8bd1144a2f4c1ad852b06e60bcc3828393175a17d420580f5005101e636986270bce033c06880c51cea0af41bc801b0a6a0144858814b08ea09a43328079035a114c18f8525008e2f6c5dc850d16d9011e1b980471d0a2e3a028c6d30c4e179c06282bd0022006c30d805117422e8c50983730f2e2bda028c05108a612c4073401b8036045408781170da61b8401c808912e22ccc2588b228113043c28385e7019e034429a81b922f6420c22f845309de104c04485750ada1a2c17f4117a1c2045659681150b5e045c05d801b01ce00444fb8b29081a13f407f835b15ba02c47d241158bce031436986e10092006c0738119022a2ccc8bd8b1e82332d041008b28822f0af459f411589562cb2088c6170c4e381c028410f8a6a1ac200dc10f1682043c3138143216214d400d850908a60a648408fdd0d1a185c5998051163219cc7a4401b9652006c8588b1e80370dbc30b852b0bce109c15e80c51d0a431c36a86ff00362cd2087c6e108fd043658786d51619041e0118011009503ce0588e2081a7125c26f907c817717f42fd8ad4816f13fc52085fd14c900ee1a5803b05850046008811f0246002a008c0b700223ec408f80bb107603840008627021203c43068f4281770354008c37906be07440eb84d3195a07ac0678011022e05ba05bc11f06be09ac05b81d103ae134c65680cf01a6002a05bc26b06f202ec08380b7016a0e54079828b04b215d42b68689060d03ce1bc835f036e043465681eb01e600441a784d9101104361bc835f09a613840dd88088217017405782150159010e0f780428053114c01440038006465a084c0031b45040e00184368003000c00040e78006039a080c003035103f6001831281f7000c09d40f98006309a07bc0031d9503c60018bdc81db000c61e40eb8006323206fc003192d036600188a48193000c56d40c780062eca061c003145903060018b1c817b000c50640b980062e12059c003170d02be00189c2815b000c53040a980062962053c003135d028e00189ac8143000c4d5409f80062bb204ec0031611026e0018a428133000c57d409780062542046c003150d022e0018a3a810f000c54f408580062b2203dc003145d01c60018aca80d3000c4ea406580062ada02fc00313e901760018a7480b7000c53b405780062f6202ac003167901461e28f38809f02a4046404b800628aa024c5090651002e001800a808f185c86a83c510523cf437f86730b062dda021c003039619a4556403d80062e6a01bce611c5e0774754403580062e0a015c003158d009e0018b068047000c539402180062d9200dc8290659) (ReplayFast.packedGroup 6 0x1b542c281fd1389002600d8a450002114c02686270016186c00780051f6227a4282800d021a02e40658009026e004c03e88eb045e20942fa8223044a3da425d80d315de2c043d186770021004e000804d161d0026065803d161d0016006801b001600040048137000a01340098a4716220434065803c8027002c00d800d001204dc53c80a503a90016002800d00162c342c08bb6800b0014006801b001602dc523841914c90016006801b14f200140068001002627a47d48b1080270004006800b0026160450e40139f5216045dd4005801204dc006800b0d6e004c002810c8027002c00680128013002400086e1001a2f6c00486d3001a006c0058a790027433c414876b03aa2c32004c00b0c360034566800100260f1c000809505ea007431380171f5a1f3421f85c91f520dec04a83b9008201cc26a849d020a0054004918b00c9005e2f1800d00020bd4306801b0016038c06e80d70aa2141c02c80bf14ca032c7154013801a006c0008423078e178c00e801301b63d02009c5e3003a3d4401b8056801f178c00e8f40801b000427482bb0b3e18bc31386e306c2006c005800d08aa038c229858b0c36003c7f6801301ce454403980610fbd004e02981750c0e0144039400f801a000422984e908aa068415d859f0b16038c2948072801b000437185528017000400586e10dc61b4c56e8b3f168200341ac85fd001e004c4fb400f8002002c3718b3f15ba17f41ac800d0dc22d043698fb11652140400740138a0a003e02488ea801b006c526400b8002154c1e386c301c2038c22985e3001e398c009800b0c1a162c34c836105760be42cf85310c1601cc2ba85ef0fbe3ccc1dc800d01021e3c1c1834f051a365c175804a8017398c274800a80271a8405d860d1c422ca456e80b113ed003e00e8a8c80172a3c4fc8adf165600742ff80f2800f180428080030fca02d2002c2530472446400f400386ae099a000c005006a000400c80210006027c08580ad015e026c047881a800700040028021000e006400180d9013200cc04640038032000c0008035000a03c4010800709fa0d640b086a8800f006404e80c70b020172002c001000e01540138019004200141b88022800b006401a800309fa003c05c86a904a620743808813004203dc34a800b0d9609f400280170026445a00bc06900de31e404b40138c360062002c35d09fa1aa440d875f221202ac261820f0ff2204c398802108ca0c7c16182c5023a00140098109222d004e04590cf00e1001618f835d00021a6c1bd838d0e2a00141a78013074e114407e863a80271dbc2d280e50cc215d4431400f802e002a001c00f0032002c1ae8003063e048400982850051004e0058003063e04843f185e300760d741438127004203dc01a800110de00ac00980250dca117c29b8f7b00da00a406b80dd012209a4016834702b24142015c08d010a021c034802f06d6083c61180a0804b009464480e30889009600582870242008400085bd004a068c01881731c0a338403b817f0566019c07880e1180622d2012c2870242038c06b80dd0de209a41828d290cbe40cc19d4013863e1fb4031803f040d000e010800b024e00d4009802506120e2c1c1802b01f605b4001816480570084000845f008600ac01c850f045a03f46c4804708c614dc5c8840f00fe19c201cc0f10c1a000c759402b9eb6178c11680e701e218347878eb300be08940f880a8804b004c010800b024e0004015804300723d6c2f18025075a16f425280f10c1a448a01cc00b024e0084009802b0086307c01c404380420234045806f131d00e607680210072000c62040398042038c0018e82804b117c005835d050e004c0108127006a00047ad85e3004a0dec29b8c570cbe41a42ce83f70b2e13941a3803901e2448c06b80dd009d00ae015816d01f603b40018e50805f0234042808900d1004e005835d0042049c000828500d60c641bb8287005e016c03a8c610c0e024c022816b19c2004c0e086e5080a01e4021806f17be03342b2825919b501d6005802106ba0c64143802f00b601d40358127028e1254011840501f201e202dc00b063200040e086e50a6e1a1c191402f850a16f47148e42804b002c0938019004203ac0008025006a307c02d80a3017200ba02dc07100b6029c03d80b3020607c461b40b986b60d8a017c02101ee303c41288291ed211ac3b580b90136157c01789e8817307543c680ae8147021405c80c300ba0cc405140b58162180420f4079816a3a6c03c8e8e816b02d405e8e8a803b175c00e40bd87c6007205ac3dd003901e61eb801c80a7014c03c403b867a00ea00dc01b0041029688c823881430d6c34a872f0f19027e0df81068113092c2614081835a05c40734073803a176c1e581ee80cb06940254053832a06046db40518fbe01441de40358002001c029837b0da600840058019229a00ac011802700aa00d407c898e806b009c1bd914d0142008c0008fb10382183461780ed006a04e4112806502da397a029c00100a6001a033c4030a92007600e8a5f03962c8c4c78af6809b14cc37082f4809701cc073401180ce0f6c5b5810100223ea47d88b6d009a1b5402540118202019c1ed8b5b16d62814040801112fa04bc07f81f11c710206229845516aa2d34296840d0bf602043d28fbd06562c52033c01b0201)) (q (ReplayFast.packedGroup 3 0x183400d8a63143606cc1b88505000e2d54123876703a9001e7d48a1b06f61b848aa81c101ce30bc5bb81f1113d000e00280110bfa0d640058253001e006c00080070fe6206c3af9109000602ac73180130846184c88b83711389004e28089c5010628ca003c0110016003400d80070b02015a003c00500160044129801b00023ea42c0840d000e2712008c00f0012001400d800b148a2bf44548032801f2a240058009003628f42c08ab8801300245448009000a3ec4000804d0036002c51e8acf13ae141404140099f6200040268453000a006c00586270012186c0078011146629ec1b880cb0f2e1b4c32a401184a6) (ReplayFast.packedGroup 1 0x2c00d80050012004412980030002298c5dc86d50b0900060008fa90006001400885fd0016094c007800d0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28843 : (runProg 6 (evenMask 217) (s28843,get4 s28843 0) p28843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h39 h40 h44 h56 h60 h72 h80 h88 h96 h103 h120 h124
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u96 (R u88 (R u72 Z1235 72) 88) 96)
  have u86 := (R u96 (R u88 (R u72 Z1241 72) 88) 96)
  have u84 := (R u96 (R u88 (R u72 Z1244 72) 88) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28843 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3848,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5121,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1866 u108 108),Z5996,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2754,Z6873,Z2754,Z2754⟩⟩,⟨⟨(R Z163 u8 8),(R (R Z4258 u84 84) u87 87),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u29 Z1260 29),(R (R Z5317 u84 84) u86 86),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2186 u108 108),Z6252,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3038,(R Z7422 u80 80),Z3038,Z3038⟩⟩,⟨⟨Z475,(R (R Z4698 u60 60) u124 124),Z475,Z475⟩,⟨Z1407,(R (R (R Z5491 u60 60) u86 86) u124 124),Z1407,Z1407⟩,⟨(R u45 Z2337 45),(R Z6418 u40 40),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3337,(R Z7606 u40 40),Z3337,Z3337⟩⟩,⟨⟨(R u44 Z572 44),Z4990,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u93 Z1595 93),Z5697,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2522,Z6662,Z2522,Z2522⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z934 u86 86),Z5176,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1949,Z6036,Z1949,Z1949⟩,⟨(R (R Z2834 u103 103) u120 120),Z7022,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4344 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1327,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1327,Z1327⟩,⟨(R Z2239 u108 108),(R Z6298 u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3158,(R (R Z7463 u40 40) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z501,(R Z4905 u84 84),Z501,Z501⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5531 u87 87),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2385 45),(R Z6502 u40 40),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3417,Z7725,Z3417,Z3417⟩⟩,⟨⟨Z605,Z5041,Z605,Z605⟩,⟨Z1723,(R (R Z5786 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u113 Z2554 113),Z6693,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4115,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z993,(R Z5213 u86 86),Z993,Z993⟩,⟨(R u39 Z1996 39),(R Z6138 u40 40),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u49 Z2901 49),(R Z7201 u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z291,(R (R Z4458 u60 60) u124 124),Z291,Z291⟩,⟨Z1353,(R Z5403 u84 84),Z1353,Z1353⟩,⟨(R (R u44 Z2267 44) u60 60),(R Z6346 u80 80),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3237,(R Z7493 u40 40),Z3237,Z3237⟩⟩,⟨⟨Z531,Z4931,Z531,Z531⟩,⟨(R u93 Z1490 93),(R (R (R Z5585 u60 60) u87 87) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u44 Z2442 44),Z6546,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3470,(R Z7804 u40 40),Z3470,Z3470⟩⟩,⟨⟨Z682,Z5067,Z682,Z682⟩,⟨Z1763,Z5842,Z1763,Z1763⟩,⟨(R u113 Z2602 113),(R (R Z6785 u40 40) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4190 u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1116 u24 24),Z5280,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z2116 109),(R Z6202 u40 40),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2993 u124 124),Z7384,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4596,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1382,(R Z5434 u86 86),Z1382,Z1382⟩,⟨(R u109 Z2320 109),Z6382,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u96 Z3300 96),(R Z7542 u40 40),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨Z555,(R Z4960 u86 86),Z555,Z555⟩,⟨(R u96 (R u93 Z1530 93) 96),(R (R Z5640 u60 60) u124 124),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u49 Z2505 49),Z6588,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3533⟩,⟨⟨Z747,(R Z5093 u86 86),Z747,Z747⟩,⟨Z1828,Z5956,Z1828,Z1828⟩,⟨(R (R Z2678 u84 84) u124 124),Z6817,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3856,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5131,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1870 u108 108),Z6008,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2782 u86 86) u120 120),Z6877,(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨(R Z167 u8 8),(R Z4280 u84 84),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u93 Z1287 93),(R (R (R (R Z5324 u60 60) u84 84) u86 86) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2191 44),Z6270,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3046 u124 124),(R Z7443 u80 80),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z485,Z4704,Z485,Z485⟩,⟨Z1413,(R Z5501 u86 86),Z1413,Z1413⟩,⟨(R u109 Z2357 109),Z6430,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3352,Z7622,Z3352,Z3352⟩⟩,⟨⟨Z576,Z5000,Z576,Z576⟩,⟨(R u96 (R u88 Z1647 88) 96),(R (R Z5705 u60 60) u124 124),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u49 Z2526 49),Z6670,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z943,Z5182,Z943,Z943⟩,⟨Z1957,(R Z6072 u40 40),Z1957,Z1957⟩,⟨(R (R (R Z2838 u87 87) u103 103) u120 120),(R Z7087 u40 40),(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R (R Z2838 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z244,(R (R (R Z4357 u60 60) u86 86) u124 124),Z244,Z244⟩,⟨Z1332,(R Z5375 u84 84),Z1332,Z1332⟩,⟨(R u44 Z2244 44),(R Z6314 u80 80),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3182,(R Z7475 u80 80),Z3182,Z3182⟩⟩,⟨⟨Z505,Z4911,Z505,Z505⟩,⟨(R u29 Z1472 29),(R (R (R Z5556 u60 60) u87 87) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2395 45),Z6514,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3451,Z7735,Z3451,Z3451⟩⟩,⟨⟨(R Z615 u108 108),Z5046,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1735,Z5800,Z1735,Z1735⟩,⟨(R u113 Z2558 113),Z6704,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4134 u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1003,(R Z5221 u86 86),Z1003,Z1003⟩,⟨(R (R u39 Z2001 39) u40 40),Z6158,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨Z2946,(R Z7271 u40 40),Z2946,Z2946⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z4502 u60 60) u124 124),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1357,(R Z5410 u84 84),Z1357,Z1357⟩,⟨(R u45 Z2303 45),Z6351,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3258,Z7500,Z3258,Z3258⟩⟩,⟨⟨Z537,Z4936,Z537,Z537⟩,⟨(R u93 Z1494 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2469,Z6554,Z2469,Z2469⟩,⟨Z3495,(R Z7813 u40 40),Z3495,Z3495⟩⟩,⟨⟨Z695,Z5072,Z695,Z695⟩,⟨Z1800,Z5852,Z1800,Z1800⟩,⟨(R u113 Z2612 113),Z6793,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4198 u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1120,Z5292,Z1120,Z1120⟩,⟨(R u44 Z2150 44),Z6214,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2997,(R (R Z7403 u40 40) u80 80),Z2997,Z2997⟩⟩,⟨⟨(R u1 Z420 1),Z4615,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1388,(R (R (R Z5440 u60 60) u86 86) u124 124),Z1388,Z1388⟩,⟨(R u109 Z2324 109),Z6387,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3318,Z7552,Z3318,Z3318⟩⟩,⟨⟨Z559,(R Z4965 u86 86),Z559,Z559⟩,⟨Z1553,Z5646,Z1553,Z1553⟩,⟨(R u113 Z2509 113),(R Z6606 u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3539⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5099 u60 60) u86 86) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u44 Z1838 44),Z5966,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u49 Z2682 49),Z6838,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,Z5136,Z894,Z894⟩,⟨(R u109 Z1906 109),Z6016,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2786 u86 86) u120 120),(R (R Z6938 u40 40) u80 80),(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩⟩,⟨⟨(R u72 Z178 72),(R Z4308 u84 84),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1309,(R Z5340 u84 84),Z1309,Z1309⟩,⟨Z2209,Z6278,Z2209,Z2209⟩,⟨(R Z3050 u124 124),(R Z7448 u80 80),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z491,(R (R Z4724 u60 60) u124 124),Z491,Z491⟩,⟨Z1427,(R Z5508 u86 86),Z1427,Z1427⟩,⟨(R u109 Z2361 109),Z6438,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3359,Z7628,Z3359,Z3359⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z5018 u60 60) u124 124),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5759,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),Z6680,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4055,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z962,(R (R Z5190 u60 60) u124 124),Z962,Z962⟩,⟨Z1967,Z6090,Z1967,Z1967⟩,⟨(R u56 Z2851 56),Z7165,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z267,(R Z4368 u86 86),Z267,Z267⟩,⟨Z1337,(R Z5380 u84 84),Z1337,Z1337⟩,⟨(R u44 Z2251 44),(R Z6328 u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3207,(R Z7481 u80 80),Z3207,Z3207⟩⟩,⟨⟨Z509,Z4919,Z509,Z509⟩,⟨(R u29 Z1477 29),(R Z5571 u87 87),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2409 109),Z6520,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3456,Z7760,Z3456,Z3456⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5054 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1751,(R (R Z5808 u60 60) u124 124),Z1751,Z1751⟩,⟨(R u49 Z2578 49),(R Z6749 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3682⟩⟩,⟨⟨⟨Z88,Z4164,Z88,Z88⟩,⟨Z1042,Z5241,Z1042,Z1042⟩,⟨(R u72 Z2069 72),Z6178,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R Z2970 u60 60),(R Z7296 u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u72 Z331 72),Z4511,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1365,(R Z5417 u84 84),Z1365,Z1365⟩,⟨(R u45 Z2312 45),Z6362,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3263,Z7518,Z3263,Z3263⟩⟩,⟨⟨Z543,(R Z4947 u84 84),Z543,Z543⟩,⟨(R u29 Z1505 29),Z5616,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2485 u80 80),Z6562,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3501,Z7839,Z3501,Z3501⟩⟩,⟨⟨(R Z718 u80 80),(R Z5081 u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1815,(R (R Z5860 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u113 Z2616 113),Z6801,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4231,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,(R (R Z5300 u60 60) u124 124),Z1167,Z1167⟩,⟨Z2161,Z6222,Z2161,Z2161⟩,⟨Z3015,(R Z7409 u80 80),Z3015,Z3015⟩⟩,⟨⟨(R u65 Z440 65),Z4652,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,(R Z5452 u86 86),Z1393,Z1393⟩,⟨Z2329,Z6398,Z2329,Z2329⟩,⟨Z3324,Z7559,Z3324,Z3324⟩⟩,⟨⟨Z563,(R (R (R Z4976 u60 60) u87 87) u124 124),Z563,Z563⟩,⟨(R u29 Z1567 29),(R (R Z5669 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2513 113),(R Z6616 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3566⟩,⟨⟨Z778,(R Z5108 u87 87),Z778,Z778⟩,⟨Z1850,Z5976,Z1850,Z1850⟩,⟨(R u113 Z2720 113),Z6844,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3876,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z930 u84 84) u86 86),Z5160,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨(R Z1945 u40 40),Z6024,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u56 Z2796 56),(R Z6951 u40 40),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4322 u86 86),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1318,(R Z5347 u84 84),Z1318,Z1318⟩,⟨Z2235,Z6292,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7453 u40 40) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z497,Z4730,Z497,Z497⟩,⟨(R u96 Z1440 96),(R Z5522 u87 87),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u109 Z2365 109),Z6448,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3385,(R Z7708 u40 40),Z3385,Z3385⟩⟩,⟨⟨(R u44 Z585 44),Z5027,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5776 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),Z6684,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4088,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z986 u84 84),(R (R Z5194 u84 84) u87 87),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1973,Z6106,Z1973,Z1973⟩,⟨(R u56 (R (R Z2865 u24 24) u40 40) 56),(R (R Z7194 u40 40) u80 80),(R u56 (R (R Z2865 u24 24) u40 40) 56),(R u56 (R (R Z2865 u24 24) u40 40) 56)⟩⟩,⟨⟨(R u72 Z277 72),(R (R (R Z4410 u60 60) u87 87) u124 124),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1345,(R (R (R Z5387 u60 60) u84 84) u124 124),Z1345,Z1345⟩,⟨(R u44 Z2260 44),(R Z6341 u80 80),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3216,(R Z7486 u80 80),Z3216,Z3216⟩⟩,⟨⟨Z518,(R Z4923 u87 87),Z518,Z518⟩,⟨(R u93 Z1486 93),(R (R (R Z5578 u60 60) u87 87) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2421 109),Z6532,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3463,(R Z7772 u40 40),Z3463,Z3463⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5058 u86 86),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1759,(R (R Z5815 u60 60) u124 124),Z1759,Z1759⟩,⟨(R u49 Z2588 49),(R Z6779 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4180 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1091 u86 86) u87 87),Z5253,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2083,Z6192,Z2083,Z2083⟩,⟨Z2989,(R Z7306 u80 80),Z2989,Z2989⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4578 u60 60) u124 124),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1375,(R (R Z5425 u86 86) u87 87),Z1375,Z1375⟩,⟨(R u109 Z2316 109),(R Z6370 u40 40),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u56 Z3272 56),(R Z7531 u40 40),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨Z547,(R Z4954 u86 86),Z547,Z547⟩,⟨(R u29 Z1509 29),Z5632,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2492 49),Z6578,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3527,Z7847,Z3527,Z3527⟩⟩,⟨⟨Z722,(R Z5086 u84 84),Z722,Z722⟩,⟨Z1821,Z5868,Z1821,Z1821⟩,⟨(R Z2652 u60 60),(R Z6810 u40 40),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4246,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1172 u24 24),(R (R Z5310 u60 60) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2182,(R Z6234 u80 80),Z2182,Z2182⟩,⟨(R Z3022 u60 60),(R Z7417 u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z459,(R (R Z4682 u60 60) u124 124),Z459,Z459⟩,⟨Z1400,(R Z5474 u86 86),Z1400,Z1400⟩,⟨(R u45 Z2333 45),Z6410,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3328,(R Z7580 u40 40),Z3328,Z3328⟩⟩,⟨⟨Z567,Z4982,Z567,Z567⟩,⟨(R u96 (R u93 Z1582 93) 96),(R (R Z5690 u60 60) u124 124),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u113 Z2517 113),Z6654,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3581⟩,⟨⟨(R (R Z798 u8 8) u32 32),(R Z5113 u87 87),(R (R Z798 u8 8) u32 32),(R (R Z798 u8 8) u32 32)⟩,⟨Z1857,Z5988,Z1857,Z1857⟩,⟨(R u56 Z2747 56),(R Z6858 u40 40),(R u56 Z2747 56),(R u56 Z2747 56)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3850,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5122,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1867,(R Z5998 u40 40),Z1867,Z1867⟩,⟨Z2768,Z6874,Z2768,Z2768⟩⟩,⟨⟨(R Z164 u8 8),(R (R Z4260 u84 84) u87 87),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u29 Z1261 29),(R (R Z5320 u84 84) u86 86),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2187,Z6254,Z2187,Z2187⟩,⟨Z3042,(R (R Z7436 u40 40) u80 80),Z3042,Z3042⟩⟩,⟨⟨Z478,(R (R Z4699 u60 60) u124 124),Z478,Z478⟩,⟨Z1408,(R (R (R Z5496 u60 60) u86 86) u124 124),Z1408,Z1408⟩,⟨(R u45 Z2338 45),(R Z6420 u40 40),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3339,(R Z7607 u40 40),Z3339,Z3339⟩⟩,⟨⟨Z573,Z4996,Z573,Z573⟩,⟨(R u96 (R u88 Z1637 88) 96),(R (R Z5699 u60 60) u124 124),(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨(R u49 Z2523 49),Z6664,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z936,Z5177,Z936,Z936⟩,⟨(R Z1950 u40 40),Z6050,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2835 u87 87) u120 120),Z7027,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4345 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1328,(R Z5361 u84 84),Z1328,Z1328⟩,⟨(R Z2240 u108 108),(R Z6309 u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3169,(R (R Z7464 u40 40) u80 80),Z3169,Z3169⟩⟩,⟨⟨Z502,(R Z4906 u86 86),Z502,Z502⟩,⟨(R u29 Z1468 29),(R (R (R Z5548 u60 60) u87 87) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2386 45),(R Z6504 u40 40),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3422,Z7728,Z3422,Z3422⟩⟩,⟨⟨(R Z612 u80 80),Z5042,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1729,(R (R Z5787 u60 60) u124 124),Z1729,Z1729⟩,⟨(R u113 Z2555 113),Z6694,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4126 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z997,(R Z5217 u86 86),Z997,Z997⟩,⟨(R (R u39 Z1998 39) u40 40),(R Z6140 u40 40),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R u113 Z2921 113),(R Z7207 u40 40),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4459 u60 60) u124 124),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1354,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1354,Z1354⟩,⟨(R (R u44 Z2268 44) u60 60),(R Z6347 u80 80),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3242,Z7495,Z3242,Z3242⟩⟩,⟨⟨Z533,Z4932,Z533,Z533⟩,⟨(R u93 Z1491 93),(R Z5586 u87 87),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u44 Z2447 44),Z6548,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3471,(R Z7808 u40 40),Z3471,Z3471⟩⟩,⟨⟨Z685,Z5068,Z685,Z685⟩,⟨Z1765,(R (R Z5844 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2603 113),(R Z6787 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4191 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1117 u24 24),(R (R Z5282 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z2122 109),(R Z6204 u40 40),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2994 u124 124),Z7390,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z4611 u60 60) u124 124),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1383,(R Z5436 u86 86),Z1383,Z1383⟩,⟨(R u109 Z2321 109),Z6384,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u96 Z3306 96),(R Z7543 u40 40),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨Z556,(R Z4961 u86 86),Z556,Z556⟩,⟨(R u93 Z1532 93),Z5641,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2506 113),Z6592,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3534⟩,⟨⟨Z748,(R Z5095 u86 86),Z748,Z748⟩,⟨(R u44 Z1832 44),Z5958,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z6831 u40 40),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3857,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5132,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1871,Z6010,Z1871,Z1871⟩,⟨(R (R Z2783 u86 86) u120 120),Z6879,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨(R u72 Z172 72),(R Z4294 u84 84),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u93 Z1292 93),(R (R Z5335 u84 84) u87 87),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2197 44),Z6272,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3047 u124 124),(R Z7444 u80 80),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z486,Z4706,Z486,Z486⟩,⟨Z1415,(R Z5502 u86 86),Z1415,Z1415⟩,⟨(R u109 Z2358 109),Z6432,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3353,Z7623,Z3353,Z3353⟩⟩,⟨⟨(R u44 Z578 44),Z5001,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R Z5706 u60 60) u124 124),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2527 49),Z6672,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z957,(R (R Z5184 u60 60) u124 124),Z957,Z957⟩,⟨Z1961,Z6078,Z1961,Z1961⟩,⟨(R u56 Z2841 56),(R Z7146 u40 40),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z247,(R (R (R Z4359 u60 60) u86 86) u124 124),Z247,Z247⟩,⟨Z1333,(R Z5376 u84 84),Z1333,Z1333⟩,⟨(R u44 Z2246 44),(R Z6316 u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3183,(R Z7477 u80 80),Z3183,Z3183⟩⟩,⟨⟨Z506,Z4912,Z506,Z506⟩,⟨(R u29 Z1473 29),(R Z5557 u87 87),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6516,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3452,(R Z7742 u40 40),Z3452,Z3452⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z5048 u60 60) u124 124),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1736,Z5801,Z1736,Z1736⟩,⟨Z2575,Z6708,Z2575,Z2575⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4135 u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1004,(R Z5230 u87 87),Z1004,Z1004⟩,⟨(R (R u39 Z2002 39) u40 40),Z6168,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨Z2965,Z7285,Z2965,Z2965⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4503 u60 60) u124 124),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1359,(R Z5411 u84 84),Z1359,Z1359⟩,⟨(R u45 Z2305 45),Z6352,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3259,(R Z7514 u40 40),Z3259,Z3259⟩⟩,⟨⟨Z539,(R (R Z4937 u84 84) u86 86),Z539,Z539⟩,⟨(R u93 Z1495 93),Z5596,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2475,Z6556,Z2475,Z2475⟩,⟨Z3496,(R Z7814 u40 40),Z3496,Z3496⟩⟩,⟨⟨Z696,(R (R Z5073 u84 84) u86 86),Z696,Z696⟩,⟨(R Z1812 u103 103),(R (R Z5854 u60 60) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2613 113),Z6795,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4202,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1121 u24 24),(R (R Z5295 u60 60) u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u44 Z2151 44),Z6216,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2998 u124 124),(R Z7405 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u1 Z421 1),Z4616,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1389,(R Z5441 u86 86),Z1389,Z1389⟩,⟨(R u109 Z2325 109),Z6388,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3319,Z7556,Z3319,Z3319⟩⟩,⟨⟨Z560,(R Z4967 u87 87),Z560,Z560⟩,⟨(R u29 Z1564 29),(R (R Z5650 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),(R Z6608 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3540⟩,⟨⟨(R Z773 u80 80),(R Z5100 u86 86),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1845,Z5968,Z1845,Z1845⟩,⟨(R u113 Z2708 113),Z6839,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z906,(R (R Z5154 u60 60) u124 124),Z906,Z906⟩,⟨(R Z1920 u103 103),Z6018,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2787,(R Z6941 u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z180 72),(R Z4310 u84 84),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1311,(R Z5342 u84 84),Z1311,Z1311⟩,⟨Z2215,Z6282,Z2215,Z2215⟩,⟨Z3051,(R Z7450 u80 80),Z3051,Z3051⟩⟩,⟨⟨Z492,(R (R Z4726 u60 60) u124 124),Z492,Z492⟩,⟨(R Z1437 u60 60),(R Z5516 u87 87),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2362 109),Z6440,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3372,Z7629,Z3372,Z3372⟩⟩,⟨⟨Z582,Z5019,Z582,Z582⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5771 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),Z6681,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4058 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z983 u84 84) u87 87),(R (R Z5191 u60 60) u124 124),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1969,Z6094,Z1969,Z1969⟩,⟨(R u56 (R Z2862 u24 24) 56),(R Z7173 u80 80),(R u56 (R Z2862 u24 24) 56),(R u56 (R Z2862 u24 24) 56)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4370 u87 87),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1342,(R Z5381 u84 84),Z1342,Z1342⟩,⟨(R u44 Z2253 44),(R Z6330 u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3208,(R Z7482 u80 80),Z3208,Z3208⟩⟩,⟨⟨Z510,Z4920,Z510,Z510⟩,⟨(R u29 Z1483 29),(R (R (R Z5574 u60 60) u87 87) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2411 109),Z6524,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3458,Z7761,Z3458,Z3458⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5055 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1753,Z5809,Z1753,Z1753⟩,⟨(R u49 Z2579 49),Z6753,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4165,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),Z5242,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u72 Z2071 72),Z6180,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R Z2972 u60 60),(R Z7298 u80 80),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z4556,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1368,(R (R Z5421 u86 86) u87 87),Z1368,Z1368⟩,⟨(R u109 Z2313 109),Z6364,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3264,Z7519,Z3264,Z3264⟩⟩,⟨⟨Z544,(R (R (R Z4949 u60 60) u84 84) u124 124),Z544,Z544⟩,⟨(R u29 Z1506 29),Z5620,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6564,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3503,Z7844,Z3503,Z3503⟩⟩,⟨⟨(R Z719 u80 80),(R Z5082 u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1817 u103 103),(R (R Z5861 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2617 113),Z6802,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4241 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1169 u24 24),(R (R Z5304 u60 60) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2170,Z6224,Z2170,Z2170⟩,⟨Z3018,(R Z7410 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4663 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,(R Z5464 u86 86),Z1394,Z1394⟩,⟨(R u45 Z2330 45),Z6400,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3325,Z7560,Z3325,Z3325⟩⟩,⟨⟨Z564,(R Z4977 u87 87),Z564,Z564⟩,⟨(R u29 Z1568 29),Z5673,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),(R Z6620 u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3572⟩,⟨⟨Z781,(R Z5109 u87 87),Z781,Z781⟩,⟨Z1851,Z5978,Z1851,Z1851⟩,⟨(R u113 Z2726 113),(R Z6848 u40 40),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3877,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z931 u84 84) u86 86),(R (R Z5162 u60 60) u124 124),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨(R Z1946 u40 40),Z6026,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6955,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z194,(R Z4332 u86 86),Z194,Z194⟩,⟨Z1321,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1321,Z1321⟩,⟨(R Z2236 u108 108),(R Z6294 u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7455 u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z498,Z4731,Z498,Z498⟩,⟨Z1442,(R Z5525 u87 87),Z1442,Z1442⟩,⟨Z2382,Z6494,Z2382,Z2382⟩,⟨Z3410,Z7718,Z3410,Z3410⟩⟩,⟨⟨Z593,Z5028,Z593,Z593⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5780 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),Z6688,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4110 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z988 u87 87),(R Z5203 u84 84),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1974,Z6114,Z1974,Z1974⟩,⟨(R u56 (R (R Z2866 u24 24) u40 40) 56),(R Z7197 u80 80),(R u56 (R (R Z2866 u24 24) u40 40) 56),(R u56 (R (R Z2866 u24 24) u40 40) 56)⟩⟩,⟨⟨(R u72 Z284 72),(R (R (R Z4411 u60 60) u87 87) u124 124),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1347,(R Z5397 u84 84),Z1347,Z1347⟩,⟨(R (R u44 Z2263 44) u60 60),(R Z6342 u80 80),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3232,(R Z7487 u80 80),Z3232,Z3232⟩⟩,⟨⟨Z519,Z4924,Z519,Z519⟩,⟨(R u93 Z1487 93),(R Z5579 u87 87),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2424 109),Z6534,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3464,Z7789,Z3464,Z3464⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5059 u87 87),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1760,Z5816,Z1760,Z1760⟩,⟨(R u49 Z2589 49),(R Z6780 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4182,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1101,(R (R Z5255 u60 60) u124 124),Z1101,Z1101⟩,⟨(R u45 Z2084 45),Z6194,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2990,(R Z7312 u40 40),Z2990,Z2990⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R (R Z4579 u60 60) u124 124),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1376,(R (R Z5426 u86 86) u87 87),Z1376,Z1376⟩,⟨(R u109 Z2317 109),(R Z6372 u40 40),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u56 Z3278 56),Z7535,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨Z548,(R Z4956 u86 86),Z548,Z548⟩,⟨(R u29 Z1510 29),(R (R Z5635 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2493 49),Z6580,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3528,Z7848,Z3528,Z3528⟩⟩,⟨⟨Z724,(R Z5087 u84 84),Z724,Z724⟩,⟨Z1822,(R (R Z5872 u60 60) u124 124),Z1822,Z1822⟩,⟨(R (R Z2675 u120 120) u124 124),Z6812,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z3761⟩⟩,⟨⟨⟨Z139,Z4247,Z139,Z139⟩,⟨(R Z1173 u24 24),(R (R Z5311 u60 60) u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2183 u108 108),(R Z6236 u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3023 u60 60),(R Z7418 u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z466,(R (R Z4683 u60 60) u124 124),Z466,Z466⟩,⟨Z1402,(R Z5476 u86 86),Z1402,Z1402⟩,⟨(R u45 Z2334 45),Z6412,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3331,Z7582,Z3331,Z3331⟩⟩,⟨⟨Z568,Z4985,Z568,Z568⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5692,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u113 Z2518 113),Z6656,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3582⟩,⟨⟨(R (R Z802 u8 8) u32 32),(R Z5114 u87 87),(R (R Z802 u8 8) u32 32),(R (R Z802 u8 8) u32 32)⟩,⟨Z1860,Z5990,Z1860,Z1860⟩,⟨(R u56 Z2748 56),(R Z6859 u40 40),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3854,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5124 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1868 u108 108),(R Z6000 u40 40),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2777,Z6875,Z2777,Z2777⟩⟩,⟨⟨Z165,(R Z4266 u84 84),Z165,Z165⟩,⟨(R u93 Z1281 93),(R (R Z5321 u84 84) u86 86),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2188 u108 108),Z6256,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3043,(R Z7438 u80 80),Z3043,Z3043⟩⟩,⟨⟨Z481,(R (R Z4700 u60 60) u124 124),Z481,Z481⟩,⟨Z1409,(R Z5498 u86 86),Z1409,Z1409⟩,⟨(R u45 Z2339 45),Z6426,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3341,(R Z7611 u40 40),Z3341,Z3341⟩⟩,⟨⟨(R u44 Z574 44),Z4997,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u96 (R u88 Z1641 88) 96),Z5700,(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,⟨(R u49 Z2524 49),Z6666,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3593⟩⟩,⟨⟨⟨Z35,Z3882,Z35,Z35⟩,⟨Z941,(R (R Z5180 u60 60) u124 124),Z941,Z941⟩,⟨Z1951,Z6062,Z1951,Z1951⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),Z7029,(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4349 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1329,(R Z5362 u84 84),Z1329,Z1329⟩,⟨Z2241,(R Z6310 u80 80),Z2241,Z2241⟩,⟨Z3180,(R (R Z7466 u40 40) u80 80),Z3180,Z3180⟩⟩,⟨⟨Z503,(R Z4907 u87 87),Z503,Z503⟩,⟨(R u29 Z1470 29),(R Z5552 u87 87),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6510,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3427,Z7729,Z3427,Z3427⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5044 u60 60) u124 124),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1730,Z5788,Z1730,Z1730⟩,⟨(R u113 Z2556 113),Z6696,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4128 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z998,(R (R (R Z5219 u60 60) u86 86) u124 124),Z998,Z998⟩,⟨(R (R u39 Z1999 39) u40 40),Z6146,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨(R u113 Z2928 113),(R Z7267 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z300,Z4467,Z300,Z300⟩,⟨Z1355,(R Z5407 u84 84),Z1355,Z1355⟩,⟨(R u45 Z2297 45),(R Z6348 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3254,Z7496,Z3254,Z3254⟩⟩,⟨⟨Z534,(R (R Z4934 u60 60) u124 124),Z534,Z534⟩,⟨(R u93 Z1492 93),Z5589,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u44 Z2454 44),Z6550,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3489,(R Z7810 u40 40),Z3489,Z3489⟩⟩,⟨⟨Z686,(R (R Z5070 u60 60) u124 124),Z686,Z686⟩,⟨(R u39 Z1770 39),(R (R Z5850 u60 60) u124 124),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2604 113),(R Z6789 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4192 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1118 u24 24),Z5283,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2136,Z6210,Z2136,Z2136⟩,⟨(R Z2995 u124 124),(R Z7398 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (R Z4612 u60 60) u124 124),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1384,(R Z5437 u86 86),Z1384,Z1384⟩,⟨(R u109 Z2322 109),Z6385,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3311 u120 120) u124 124),(R Z7544 u40 40),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨Z557,(R (R (R Z4963 u60 60) u86 86) u124 124),Z557,Z557⟩,⟨(R u93 Z1533 93),(R (R Z5644 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),Z6596,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3536⟩,⟨⟨Z750,(R Z5096 u86 86),Z750,Z750⟩,⟨(R u44 Z1833 44),Z5962,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6833,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5133,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6012,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2784 u86 86) u120 120),Z6897,(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩⟩,⟨⟨(R u72 Z174 72),(R (R (R Z4302 u60 60) u84 84) u124 124),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1304,(R (R (R (R Z5337 u60 60) u84 84) u87 87) u124 124),Z1304,Z1304⟩,⟨(R u44 Z2198 44),Z6274,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3048 u124 124),(R (R Z7445 u40 40) u80 80),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z488,Z4708,Z488,Z488⟩,⟨Z1416,(R (R (R Z5506 u60 60) u86 86) u124 124),Z1416,Z1416⟩,⟨(R u109 Z2359 109),Z6434,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3355,Z7625,Z3355,Z3355⟩⟩,⟨⟨Z579,Z5012,Z579,Z579⟩,⟨(R u96 (R Z1655 u80 80) 96),Z5754,(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u49 Z2528 49),Z6676,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z959,Z5185,Z959,Z959⟩,⟨Z1962,Z6080,Z1962,Z1962⟩,⟨(R u56 Z2842 56),(R Z7148 u40 40),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z255,(R Z4362 u86 86),Z255,Z255⟩,⟨Z1335,(R Z5377 u84 84),Z1335,Z1335⟩,⟨(R u44 Z2247 44),(R (R Z6318 u40 40) u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3195,(R Z7478 u80 80),Z3195,Z3195⟩⟩,⟨⟨Z507,Z4915,Z507,Z507⟩,⟨(R u29 Z1474 29),(R (R (R Z5569 u60 60) u87 87) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6517,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3454,(R Z7743 u40 40),Z3454,Z3454⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5049,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1749,(R (R Z5804 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u49 Z2576 49),Z6712,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4155,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1005,(R (R (R Z5232 u60 60) u87 87) u124 124),Z1005,Z1005⟩,⟨(R u39 Z2003 39),Z6170,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R Z2967 u60 60),(R Z7293 u80 80),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z321 u8 8),Z4506,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1360,(R (R (R Z5415 u60 60) u84 84) u124 124),Z1360,Z1360⟩,⟨(R u45 Z2309 45),Z6358,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3260,Z7516,Z3260,Z3260⟩⟩,⟨⟨Z541,(R (R Z4938 u84 84) u87 87),Z541,Z541⟩,⟨(R u93 Z1498 93),(R (R Z5614 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6558,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3498,Z7833,Z3498,Z3498⟩⟩,⟨⟨Z714,(R (R Z5074 u84 84) u87 87),Z714,Z714⟩,⟨(R Z1813 u103 103),Z5855,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2614 113),(R Z6798 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4216,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1160,Z5297,Z1160,Z1160⟩,⟨(R u44 Z2152 44),Z6218,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2999,(R Z7406 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z429,Z4620,Z429,Z429⟩,⟨Z1390,(R Z5449 u86 86),Z1390,Z1390⟩,⟨(R u109 Z2326 109),Z6392,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3320,Z7557,Z3320,Z3320⟩⟩,⟨⟨Z561,(R Z4970 u87 87),Z561,Z561⟩,⟨(R u29 Z1565 29),(R (R Z5651 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),(R Z6610 u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3542⟩,⟨⟨(R Z774 u80 80),(R Z5103 u87 87),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1847,(R Z5970 u80 80),Z1847,Z1847⟩,⟨(R u113 Z2713 113),(R Z6840 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z5158,Z907,Z907⟩,⟨Z1924,Z6020,Z1924,Z1924⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z6944 u80 80),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z182,(R Z4312 u84 84),Z182,Z182⟩,⟨Z1315,(R Z5343 u84 84),Z1315,Z1315⟩,⟨Z2230,Z6284,Z2230,Z2230⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7451 u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z495,(R (R Z4727 u60 60) u124 124),Z495,Z495⟩,⟨(R (R Z1438 u32 32) u60 60),(R (R (R Z5518 u60 60) u87 87) u124 124),(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨(R u109 Z2363 109),Z6442,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3373,(R Z7706 u40 40),Z3373,Z3373⟩⟩,⟨⟨(R u44 Z583 44),Z5023,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5772,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),Z6682,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4064 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z984 u84 84) u87 87),Z5192,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1971,Z6100,Z1971,Z1971⟩,⟨(R u56 (R (R Z2863 u24 24) u40 40) 56),(R Z7191 u80 80),(R u56 (R (R Z2863 u24 24) u40 40) 56),(R u56 (R (R Z2863 u24 24) u40 40) 56)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4384 u87 87),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1343,(R Z5383 u84 84),Z1343,Z1343⟩,⟨(R u44 Z2255 44),(R Z6334 u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3209,(R Z7484 u80 80),Z3209,Z3209⟩⟩,⟨⟨Z511,(R Z4921 u84 84),Z511,Z511⟩,⟨(R u93 Z1484 93),(R Z5575 u87 87),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2412 109),Z6528,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3460,(R Z7770 u40 40),Z3460,Z3460⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5056,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1755,Z5810,Z1755,Z1755⟩,⟨(R u49 Z2586 49),(R Z6764 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4178 u60 60) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1056 29),(R (R Z5244 u60 60) u124 124),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u72 Z2074 72),Z6182,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2978,(R Z7303 u80 80),Z2978,Z2978⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4564,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1369,(R (R Z5422 u86 86) u87 87),Z1369,Z1369⟩,⟨(R u109 Z2314 109),Z6366,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u56 Z3266 56),Z7521,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z545,(R (R Z4952 u86 86) u87 87),Z545,Z545⟩,⟨(R u29 Z1507 29),(R (R Z5622 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6568,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3505,Z7845,Z3505,Z3505⟩⟩,⟨⟨(R Z720 u80 80),(R Z5083 u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1818,(R (R Z5866 u60 60) u124 124),Z1818,Z1818⟩,⟨Z2628,Z6805,Z2628,Z2628⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4242 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1170 u24 24),Z5305,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2179,Z6226,Z2179,Z2179⟩,⟨(R Z3020 u60 60),(R Z7412 u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4664 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1395,(R Z5466 u86 86),Z1395,Z1395⟩,⟨(R u45 Z2331 45),Z6406,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3326,Z7562,Z3326,Z3326⟩⟩,⟨⟨Z565,(R Z4978 u87 87),Z565,Z565⟩,⟨(R u29 Z1569 29),Z5675,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2515 113),(R Z6624 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3575⟩,⟨⟨Z784,(R Z5110 u87 87),Z784,Z784⟩,⟨Z1854,Z5980,Z1854,Z1854⟩,⟨Z2734,Z6850,Z2734,Z2734⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z932 u84 84) u86 86),Z5163,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R Z1947 u40 40),Z6028,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u39 Z2803 39),(R Z7010 u40 40),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4334 u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1322,(R Z5353 u84 84),Z1322,Z1322⟩,⟨(R Z2237 u108 108),(R Z6295 u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7459 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z499,Z4732,Z499,Z499⟩,⟨(R u96 Z1445 96),(R Z5527 u87 87),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u45 Z2383 45),Z6496,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3412,Z7722,Z3412,Z3412⟩⟩,⟨⟨Z594,Z5036,Z594,Z594⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5781,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),Z6690,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4111 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z991,(R (R (R Z5205 u60 60) u84 84) u124 124),Z991,Z991⟩,⟨Z1975,Z6126,Z1975,Z1975⟩,⟨Z2893,(R Z7199 u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u72 Z286 72),(R Z4415 u87 87),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1348,(R (R (R Z5400 u60 60) u84 84) u124 124),Z1348,Z1348⟩,⟨(R u44 Z2264 44),(R Z6343 u80 80),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3234,(R Z7488 u80 80),Z3234,Z3234⟩⟩,⟨⟨Z522,Z4928,Z522,Z522⟩,⟨(R u93 Z1488 93),(R Z5580 u87 87),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2435,Z6536,Z2435,Z2435⟩,⟨Z3465,Z7792,Z3465,Z3465⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5060,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1761,(R (R Z5840 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u49 Z2590 49),(R Z6782 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4183,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1112,Z5272,Z1112,Z1112⟩,⟨(R u45 Z2090 45),Z6196,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2991,Z7315,Z2991,Z2991⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R Z4580 u60 60) u124 124),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1380,(R (R (R (R Z5428 u60 60) u86 86) u87 87) u124 124),Z1380,Z1380⟩,⟨(R u109 Z2318 109),Z6378,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3293,(R Z7540 u40 40),Z3293,Z3293⟩⟩,⟨⟨Z550,(R Z4957 u86 86),Z550,Z550⟩,⟨(R u96 (R u93 Z1527 93) 96),Z5636,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u49 Z2496 49),Z6582,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3530,Z7851,Z3530,Z3530⟩⟩,⟨⟨Z729,(R (R Z5088 u86 86) u87 87),Z729,Z729⟩,⟨(R u44 Z1826 44),Z5935,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6813,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,Z3762⟩⟩,⟨⟨⟨Z141,(R (R Z4254 u84 84) u86 86),Z141,Z141⟩,⟨Z1254,Z5312,Z1254,Z1254⟩,⟨(R Z2184 u108 108),Z6238,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3024 u60 60),(R Z7419 u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z471,Z4687,Z471,Z471⟩,⟨Z1403,(R (R (R Z5478 u60 60) u86 86) u124 124),Z1403,Z1403⟩,⟨(R u45 Z2335 45),Z6414,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3333,Z7583,Z3333,Z3333⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4988 u60 60) u124 124),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1591 93),Z5693,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2519 113),Z6658,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3585⟩,⟨⟨(R (R Z803 u8 8) u32 32),Z5115,(R (R Z803 u8 8) u32 32),(R (R Z803 u8 8) u32 32)⟩,⟨Z1863,Z5992,Z1863,Z1863⟩,⟨(R u56 Z2749 56),(R Z6862 u40 40),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3855,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5125,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1869 u108 108),Z6006,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2781 u120 120),Z6876,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z166 u8 8),(R Z4276 u84 84),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u93 Z1286 93),(R (R Z5322 u84 84) u86 86),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2189,Z6258,Z2189,Z2189⟩,⟨Z3044,(R Z7442 u80 80),Z3044,Z3044⟩⟩,⟨⟨Z483,Z4702,Z483,Z483⟩,⟨Z1412,(R (R (R Z5500 u60 60) u86 86) u124 124),Z1412,Z1412⟩,⟨(R u109 Z2356 109),Z6428,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3351,Z7618,Z3351,Z3351⟩⟩,⟨⟨(R u44 Z575 44),(R (R Z4999 u60 60) u124 124),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u96 (R u88 Z1643 88) 96),Z5701,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u49 Z2525 49),Z6668,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z942,Z5181,Z942,Z942⟩,⟨Z1956,(R Z6070 u40 40),Z1956,Z1956⟩,⟨(R (R (R Z2837 u87 87) u103 103) u120 120),(R Z7080 u80 80),(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R (R Z2837 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4350 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1330,(R Z5373 u84 84),Z1330,Z1330⟩,⟨(R u44 Z2243 44),(R Z6312 u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3181,(R (R Z7467 u40 40) u80 80),Z3181,Z3181⟩⟩,⟨⟨Z504,Z4908,Z504,Z504⟩,⟨(R u29 Z1471 29),(R Z5554 u87 87),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2394 45),Z6512,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3430,(R Z7733 u40 40),Z3430,Z3430⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5045,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1734,(R (R Z5799 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u113 Z2557 113),Z6700,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4130 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z999,(R Z5220 u86 86),Z999,Z999⟩,⟨(R (R u39 Z2000 39) u40 40),Z6150,(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨(R u113 Z2934 113),(R Z7268 u40 40),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z314,Z4474,Z314,Z314⟩,⟨Z1356,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1356,Z1356⟩,⟨(R u45 Z2299 45),Z6350,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3255,Z7497,Z3255,Z3255⟩⟩,⟨⟨Z536,Z4935,Z536,Z536⟩,⟨(R u93 Z1493 93),Z5593,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2459 u40 40),Z6552,(R Z2459 u40 40),(R Z2459 u40 40)⟩,⟨Z3493,(R Z7811 u40 40),Z3493,Z3493⟩⟩,⟨⟨Z694,Z5071,Z694,Z694⟩,⟨Z1789,(R (R Z5851 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u113 Z2605 113),(R Z6791 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4194 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1119 u24 24),Z5284,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u44 Z2138 44),Z6212,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z2996 u124 124),(R Z7400 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4614,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1385,(R Z5438 u86 86),Z1385,Z1385⟩,⟨(R u109 Z2323 109),Z6386,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3317,(R Z7545 u40 40),Z3317,Z3317⟩⟩,⟨⟨Z558,(R Z4964 u86 86),Z558,Z558⟩,⟨(R u93 Z1536 93),Z5645,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2508 113),Z6600,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3538⟩,⟨⟨(R Z771 u80 80),(R Z5097 u86 86),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1834,Z5964,Z1834,Z1834⟩,⟨Z2681,Z6834,Z2681,Z2681⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z883,(R (R Z5135 u60 60) u124 124),Z883,Z883⟩,⟨(R u109 Z1905 109),Z6014,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2785 u86 86),Z6911,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z176,(R Z4306 u84 84),Z176,Z176⟩,⟨Z1307,(R (R Z5338 u84 84) u87 87),Z1307,Z1307⟩,⟨(R u44 Z2199 44),Z6276,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z3049 u124 124),(R Z7447 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z489,(R (R Z4723 u60 60) u124 124),Z489,Z489⟩,⟨Z1421,(R (R (R Z5507 u60 60) u86 86) u124 124),Z1421,Z1421⟩,⟨(R u109 Z2360 109),Z6436,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3357,Z7626,Z3357,Z3357⟩⟩,⟨⟨(R u44 Z580 44),Z5014,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5758 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),Z6678,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4051,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z960,Z5186,Z960,Z960⟩,⟨Z1963,Z6082,Z1963,Z1963⟩,⟨(R u56 Z2845 56),Z7159,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z264,(R Z4364 u86 86),Z264,Z264⟩,⟨Z1336,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1336,Z1336⟩,⟨(R u44 Z2249 44),(R Z6326 u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3206,(R Z7480 u80 80),Z3206,Z3206⟩⟩,⟨⟨Z508,(R (R Z4918 u60 60) u124 124),Z508,Z508⟩,⟨(R u29 Z1475 29),(R Z5570 u87 87),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2398 45),Z6518,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3455,Z7754,Z3455,Z3455⟩⟩,⟨⟨Z618,Z5050,Z618,Z618⟩,⟨Z1750,Z5806,Z1750,Z1750⟩,⟨(R u49 Z2577 49),Z6748,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3680⟩⟩,⟨⟨⟨Z87,Z4163,Z87,Z87⟩,⟨Z1009,(R Z5234 u87 87),Z1009,Z1009⟩,⟨Z2067,(R Z6174 u80 80),Z2067,Z2067⟩,⟨(R Z2969 u60 60),(R Z7294 u80 80),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u72 Z328 72),Z4510,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1362,(R (R (R Z5416 u60 60) u84 84) u124 124),Z1362,Z1362⟩,⟨(R u45 Z2310 45),Z6360,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3261,Z7517,Z3261,Z3261⟩⟩,⟨⟨Z542,(R Z4942 u84 84),Z542,Z542⟩,⟨(R u93 Z1499 93),Z5615,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6560,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3500,Z7835,Z3500,Z3500⟩⟩,⟨⟨Z715,(R Z5075 u84 84),Z715,Z715⟩,⟨(R Z1814 u103 103),Z5856,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2615 113),Z6800,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4229,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1165,Z5298,Z1165,Z1165⟩,⟨Z2156,Z6220,Z2156,Z2156⟩,⟨Z3011,(R Z7407 u80 80),Z3011,Z3011⟩⟩,⟨⟨(R u65 Z434 65),Z4649,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1391,(R (R (R Z5451 u60 60) u86 86) u124 124),Z1391,Z1391⟩,⟨(R u109 Z2328 109),Z6394,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3323,Z7558,Z3323,Z3323⟩⟩,⟨⟨Z562,(R Z4973 u87 87),Z562,Z562⟩,⟨(R u29 Z1566 29),Z5666,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2512 113),(R Z6612 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3543⟩,⟨⟨Z776,(R Z5105 u87 87),Z776,Z776⟩,⟨Z1848,Z5974,Z1848,Z1848⟩,⟨(R u113 Z2714 113),Z6842,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z929,Z5159,Z929,Z929⟩,⟨Z1943,Z6022,Z1943,Z1943⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6946,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u72 Z185 72),(R Z4320 u86 86),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1316,(R Z5345 u84 84),Z1316,Z1316⟩,⟨Z2233,Z6286,Z2233,Z2233⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7452 u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z496,(R (R Z4728 u60 60) u124 124),Z496,Z496⟩,⟨(R (R Z1439 u32 32) u60 60),(R Z5520 u87 87),(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨(R u109 Z2364 109),Z6446,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3382,(R Z7707 u40 40),Z3382,Z3382⟩⟩,⟨⟨(R u44 Z584 44),(R (R Z5026 u60 60) u124 124),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5773,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),Z6683,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4084,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R Z5193 u84 84) u86 86),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1972,Z6102,Z1972,Z1972⟩,⟨(R u56 (R (R Z2864 u24 24) u40 40) 56),(R Z7192 u80 80),(R u56 (R (R Z2864 u24 24) u40 40) 56),(R u56 (R (R Z2864 u24 24) u40 40) 56)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4402 u87 87),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1344,(R Z5385 u84 84),Z1344,Z1344⟩,⟨(R u44 Z2257 44),(R Z6336 u80 80),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3211,(R Z7485 u80 80),Z3211,Z3211⟩⟩,⟨⟨Z512,(R Z4922 u86 86),Z512,Z512⟩,⟨(R u93 Z1485 93),(R Z5576 u87 87),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2420 109),Z6530,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3462,(R Z7771 u40 40),Z3462,Z3462⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5057 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1756,(R (R Z5814 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u49 Z2587 49),Z6775,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4179 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1057 29),Z5245,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6190,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2979,(R Z7305 u80 80),Z2979,Z2979⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4568,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1370,(R (R Z5424 u86 86) u87 87),Z1370,Z1370⟩,⟨(R u109 Z2315 109),Z6368,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3267,(R Z7523 u40 40),Z3267,Z3267⟩⟩,⟨⟨Z546,(R Z4953 u86 86),Z546,Z546⟩,⟨(R u29 Z1508 29),Z5623,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2490 49),(R Z6572 u40 40),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3506,Z7846,Z3506,Z3506⟩⟩,⟨⟨(R Z721 u80 80),(R (R (R Z5085 u60 60) u84 84) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u44 Z1820 44),(R (R Z5867 u60 60) u124 124),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u56 Z2647 56),Z6807,(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4243 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1171 u24 24),Z5306,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2180,Z6232,Z2180,Z2180⟩,⟨(R Z3021 u60 60),(R (R Z7415 u40 40) u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z455,Z4667,Z455,Z455⟩,⟨Z1396,(R (R (R Z5470 u60 60) u86 86) u124 124),Z1396,Z1396⟩,⟨(R u45 Z2332 45),Z6408,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3327,Z7563,Z3327,Z3327⟩⟩,⟨⟨Z566,Z4981,Z566,Z566⟩,⟨(R u96 (R u93 Z1580 93) 96),(R (R Z5677 u60 60) u124 124),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u113 Z2516 113),(R Z6628 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3577⟩,⟨⟨Z790,(R (R (R Z5112 u60 60) u87 87) u124 124),Z790,Z790⟩,⟨Z1856,Z5986,Z1856,Z1856⟩,⟨(R u56 Z2738 56),(R Z6857 u40 40),(R u56 Z2738 56),(R u56 Z2738 56)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z933 u84 84),(R (R Z5175 u60 60) u124 124),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1948 u40 40),Z6034,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u39 Z2807 39),(R Z7011 u40 40),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4336 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1323,(R Z5358 u84 84),Z1323,Z1323⟩,⟨(R Z2238 u108 108),(R Z6296 u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7462 u40 40) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z500,Z4904,Z500,Z500⟩,⟨(R u96 Z1451 96),(R (R (R Z5529 u60 60) u87 87) u124 124),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6500,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3413,Z7724,Z3413,Z3413⟩⟩,⟨⟨Z599,(R (R Z5039 u60 60) u124 124),Z599,Z599⟩,⟨Z1712,Z5782,Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z6692,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4112 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z992,(R Z5206 u84 84),Z992,Z992⟩,⟨Z1976,Z6130,Z1976,Z1976⟩,⟨(R u49 Z2895 49),(R Z7200 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z288 72),(R Z4418 u87 87),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1349,(R Z5401 u84 84),Z1349,Z1349⟩,⟨(R (R u44 Z2266 44) u60 60),(R Z6344 u80 80),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3235,Z7490,Z3235,Z3235⟩⟩,⟨⟨Z524,Z4930,Z524,Z524⟩,⟨(R u93 Z1489 93),(R (R (R Z5584 u60 60) u87 87) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u44 Z2441 44),(R Z6540 u40 40),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3467,(R Z7803 u40 40),Z3467,Z3467⟩⟩,⟨⟨Z671,Z5066,Z671,Z671⟩,⟨Z1762,Z5841,Z1762,Z1762⟩,⟨(R u49 Z2591 49),(R Z6783 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4187,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1114,(R (R Z5274 u60 60) u124 124),Z1114,Z1114⟩,⟨(R u109 Z2110 109),Z6200,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2992,Z7327,Z2992,Z2992⟩⟩,⟨⟨(R u72 Z392 72),Z4595,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1381,(R (R Z5429 u86 86) u87 87),Z1381,Z1381⟩,⟨(R u109 Z2319 109),Z6380,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u96 Z3294 96),(R Z7541 u40 40),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨Z551,(R Z4959 u86 86),Z551,Z551⟩,⟨(R u96 (R u93 Z1529 93) 96),Z5638,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u49 Z2497 49),Z6584,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3531⟩,⟨⟨Z741,(R Z5089 u86 86),Z741,Z741⟩,⟨(R u44 Z1827 44),Z5954,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6814,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3763⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4256 u84 84) u86 86),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u29 Z1255 29),(R (R Z5314 u84 84) u86 86),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2185 u108 108),Z6242,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3037,(R Z7421 u80 80),Z3037,Z3037⟩⟩,⟨⟨Z472,Z4689,Z472,Z472⟩,⟨Z1406,(R Z5488 u86 86),Z1406,Z1406⟩,⟨(R u45 Z2336 45),Z6416,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3335,Z7587,Z3335,Z3335⟩⟩,⟨⟨Z570,Z4989,Z570,Z570⟩,⟨(R u93 Z1592 93),(R (R Z5695 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2521 113),Z6660,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3586⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5117,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1865 u108 108),Z5994,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2750 56),Z6869,(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3847⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28843 ok28843)
