import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s28911 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 7084261378811794538524) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115490054320) (lf 7896107283534492270646) (lf 106115490054320) (lf 106115490054320)) (node (lf 1990887) (lf 891820483057057800) (lf 1990887) (lf 1990887))) (node (node (lf 13758472325) (lf 3187075) (lf 13758472325) (lf 13758472325)) (node (lf 91277957943850287122169870) (lf 9371954881531346681884) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7181279307) (lf 135250333057032) (lf 7181279307) (lf 7181279307)) (node (lf 16040943819) (lf 8781442893991406600212) (lf 16040943819) (lf 16040943819))) (node (node (lf 118208171532423) (lf 1008893184392585246) (lf 118208171532423) (lf 118208171532423)) (node (lf 134702322458773) (lf 7084333443002902364200) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 107762541953056) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007221) (lf 1107993268392067104) (lf 2007221) (lf 2007221))) (node (node (lf 8191210140077751713934) (lf 878307492667850806) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 417835) (lf 7379508373079091216430) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 1098987171132375110) (lf 1728715) (lf 1728715)) (node (lf 3211529) (lf 8781541992974418231352) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3490125) (lf 872488965) (lf 872488965)) (node (lf 1044936280432255140) (lf 6715389547731715719196) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 125908377247941) (lf 7822338327135587500096) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564517) (lf 129749620555784) (lf 7852564517) (lf 7852564517))) (node (node (lf 96217938911367) (lf 878296495806578716) (lf 96217938911367) (lf 96217938911367)) (node (lf 1450033) (lf 7895981169550786134046) (lf 1450033) (lf 1450033)) (node (lf 114912724082829) (lf 698139315632504846) (lf 114912724082829) (lf 114912724082829)) (node (lf 909359) (lf 1071939182068498454) (lf 909359) (lf 909359))) (node (node (lf 5972877321) (lf 1144006675268616232) (lf 5972877321) (lf 5972877321)) (node (lf 93696104730989123407757334) (lf 7822320299542938452008) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 891802896575283236) (lf 1761367) (lf 1761367)) (node (lf 17114783927) (lf 1108019656671526944) (lf 17114783927) (lf 17114783927))) (node (node (lf 1466531) (lf 954868685058244672) (lf 1466531) (lf 1466531)) (node (lf 4362575901) (lf 9371810776238875213870) (lf 4362575901) (lf 4362575901)) (node (lf 1810645) (lf 1071986464089030764) (lf 1810645) (lf 1810645)) (node (lf 3522845) (lf 8781695121958818873412) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1006706695) (lf 3473751) (lf 1006706695) (lf 1006706695)) (node (lf 90673421184014633310388236) (lf 7379508363183486566428) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1646665) (lf 9371909869724328706120) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 78071231414286) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013723795) (lf 954870333855924252) (lf 12013723795) (lf 12013723795)) (node (lf 12953460911) (lf 7896017198347805163550) (lf 12953460911) (lf 12953460911)) (node (lf 7449665551) (lf 81372115107860) (lf 7449665551) (lf 7449665551)) (node (lf 909361) (lf 1071939182068957206) (lf 909361) (lf 909361))) (node (node (lf 1269787) (lf 1008913530458210348) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 9371729710346070769708) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553951382) (lf 1107976778201088038) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1040507) (lf 792724799788285990) (lf 1040507) (lf 1040507))) (node (node (lf 1368103) (lf 963880284506996808) (lf 1368103) (lf 1368103)) (node (lf 4362592303) (lf 7084369478396991160372) (lf 4362592303) (lf 4362592303)) (node (lf 15101321431) (lf 1071939182068416520) (lf 15101321431) (lf 15101321431)) (lf 3326247))) (node (node (node (lf 9740205152082650513412) (lf 3178857) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 6936768500368374268044) (lf 7896071240443822080028) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933703852041) (lf 85221680726024) (lf 48933703852041) (lf 48933703852041)) (node (lf 15503777959) (lf 1044916484389994516) (lf 15503777959) (lf 15503777959))) (node (node (lf 954862087049461892) (lf 878300893987373086) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 64324987412517) (lf 7822320294045380313118) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101206729) (lf 747682760361295894) (lf 15101206729) (lf 15101206729)) (node (lf 16443662515) (lf 1107976775717404704) (lf 16443662515) (lf 16443662515))) (node (node (lf 846763051944411276) (lf 864790095440904244) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12416639157) (lf 8265006130714777223212) (lf 12416639157) (lf 12416639157)) (node (lf 761931) (lf 1071957876786708536) (lf 761931) (lf 761931)) (node (lf 1148553160883421374) (lf 8560226095687728234544) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1384489) (lf 1144030864524427348) (lf 1384489) (lf 1384489)) (node (lf 12819226783) (lf 7822338320538517733428) (lf 12819226783) (lf 12819226783)) (node (lf 15101313244) (lf 90165859352584) (lf 15101313244) (lf 15101313244)) (lf 3424565)))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 1335429) (lf 1335429)) (node (lf 101716168335525) (lf 7895918118056491204636) (lf 101716168335525) (lf 101716168335525)) (node (lf 614467) (lf 8265060179407863906358) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 1062957271447273480) (lf 1925315) (lf 1925315))) (node (node (lf 7527046286980775231620) (lf 3383707) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318524477583) (lf 7084306415907579953182) (lf 97318524477583) (lf 97318524477583)) (node (lf 42336231399437) (lf 85221546655756) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 8781587009179482718228) (lf 7315497005) (lf 7315497005))) (node (node (lf 963870386419851410) (lf 1144021518340046878) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9002839869819446395028) (lf 7822230227550390878248) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974708232082422267924) (lf 114359611818016) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443547829) (lf 114355115524128) (lf 16443547829) (lf 16443547829))) (node (node (lf 4362346527) (lf 963870386754863158) (lf 4362346527) (lf 4362346527)) (node (lf 1548459) (lf 8264952088618760306734) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 1062963871671484496) (lf 1810525) (lf 1810525)) (node (lf 3162383) (lf 7674737355146901635140) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3440975) (lf 2483134469) (lf 2483134469)) (node (lf 11745468587) (lf 8264916049926136627228) (lf 11745468587) (lf 11745468587)) (node (lf 8412634141899923931268) (lf 7896161332227578953792) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 1062977062656868360) (lf 15638241477) (lf 15638241477))) (node (node (lf 14027202703) (lf 878300893853155356) (lf 14027202703) (lf 14027202703)) (node (lf 35737416622121) (lf 6715398556030482104350) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912724033677) (lf 792718756098211854) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654017663206) (lf 8781388851895389683734) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 5972959253) (lf 864785697394393132) (lf 5972959253) (lf 5972959253)) (node (lf 105015777091751) (lf 7896125290236420390952) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426781003847) (lf 1071946878649925659) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310421719) (lf 7231952429390097743908) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 88255274378863047984037892) (lf 963875879145463872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559221) (lf 8265042160611307880494) (lf 12953559221) (lf 12953559221)) (node (lf 1810589) (lf 882782497342062600) (lf 1810589) (lf 1810589)) (node (lf 3473695) (lf 1062958370959065158) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617368583) (lf 3391835) (lf 2617368583) (lf 2617368583)) (node (lf 97318390292645) (lf 8264952078723155656732) (lf 97318390292645) (lf 97318390292645)) (node (lf 40136939708425) (lf 9371900864724097204300) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 6051207677487115059220) (lf 7986798663) (lf 7986798663))) (node (node (lf 3557007381) (lf 1008895937198424092) (lf 3557007381) (lf 3557007381)) (node (lf 12953460905) (lf 7379517371482252951582) (lf 12953460905) (lf 12953460905)) (node (lf 12322920488879407022094) (lf 828747553519894548) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 7315726385) (lf 828752495148040224) (lf 7315726385) (lf 7315726385))) (node (node (lf 1286299) (lf 900815587817930787) (lf 1286299) (lf 1286299)) (node (lf 35737953558581) (lf 8264952087519248678956) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348821) (lf 936845489918836784) (lf 53332287348821) (lf 53332287348821)) (node (lf 16376496348) (lf 8560226090190170095654) (lf 16376496348) (lf 16376496348))) (node (node (lf 88858040197222780681601030) (lf 954875276826345539) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228309023) (lf 8264961099116549947444) (lf 4228309023) (lf 4228309023)) (node (lf 14967038111) (lf 101158828113928) (lf 14967038111) (lf 14967038111)) (lf 3457325))) (node (node (node (lf 13624254603) (lf 3506539) (lf 13624254603) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 7896107269240841109532) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614661) (lf 90170355646472) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282128667113555558440) (lf 6125057704176870785044) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2080563219) (lf 864777994370547742) (lf 2080563219) (lf 2080563219)) (node (lf 93089501971846011145191444) (lf 7896125284738862252062) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430150867) (lf 891797948437413910) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 1062946276330831904) (lf 2007157) (lf 2007157))) (node (node (lf 8117414155484147122316) (lf 954862087988478004) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115288703145) (lf 8265042159511796252716) (lf 106115288703145) (lf 106115288703145)) (node (lf 1007711) (lf 107758045659163) (lf 1007711) (lf 1007711)) (node (lf 3162371) (lf 8707908134668730171440) (lf 3162371) (lf 3162371))) (node (node (lf 57727112241189) (lf 1008923970718318659) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362592313) (lf 8265096207105371308084) (lf 4362592313) (lf 4362592313)) (node (lf 843877) (lf 882802288551657480) (lf 843877) (lf 843877)) (lf 3359031)))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 1335431) (lf 1335431)) (node (lf 128105521160359) (lf 6641584557038233780252) (lf 128105521160359) (lf 128105521160359)) (node (lf 1663171) (lf 8265105215404137693238) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 108857557303304) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3154370575) (lf 3506559) (lf 3154370575) (lf 3154370575)) (node (lf 131403384971407) (lf 8264898036627138740254) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132458639373) (lf 828747552983023628) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676941) (lf 8781695095570539806740) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214780949) (lf 878301994170105896) (lf 2214780949) (lf 2214780949)) (node (lf 31339772698647) (lf 7527091329569755938856) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330671253) (lf 129752774836256) (lf 121510330671253) (lf 121510330671253)) (node (lf 13798732086116386390102) (lf 130849266401312) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 6509830173) (lf 1008913531129298998) (lf 6509830173) (lf 6509830173)) (node (lf 1564827) (lf 7896026214343152943150) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 129752774836312) (lf 6241820749) (lf 6241820749)) (node (lf 3424537) (lf 8781541999571487998020) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000375941) (lf 3391829) (lf 10000375941) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 7379481341585722294300) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839069255) (lf 9371909865326282195008) (lf 5839069255) (lf 5839069255)) (node (lf 15906676901) (lf 1099009158747635720) (lf 15906676901) (lf 15906676901))) (node (node (lf 13960085646) (lf 864776894858919964) (lf 13960085646) (lf 13960085646)) (node (lf 3288703017) (lf 7895990176750040891422) (lf 3288703017) (lf 3288703017)) (node (lf 8707854109071898132620) (lf 936833944174329870) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139654017630382) (lf 7674674279463350894614) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 3825475593) (lf 900827139401121836) (lf 3825475593) (lf 3825475593)) (node (lf 135802102669479) (lf 8265096200508301541416) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 828753601303609382) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577896681) (lf 9002839860469435924516) (lf 16577896681) (lf 16577896681))) (node (node (lf 99517413499013) (lf 1008913531800387648) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685058221) (lf 8265060175009817395246) (lf 12685058221) (lf 12685058221)) (node (lf 8523620447) (lf 792714901499052040) (lf 8523620447) (lf 8523620447)) (node (lf 3195173) (lf 8781695123058330501190) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134610055) (lf 3318163) (lf 10134610055) (lf 10134610055)) (node (lf 130303739125901) (lf 7527091322972686172188) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933166964745) (lf 9371909876321398472788) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577798375) (lf 738671705165398036) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516339626131) (lf 1144000075715338268) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282405043) (lf 9371765731446508404766) (lf 12282405043) (lf 12282405043)) (node (lf 663629) (lf 85222083985428) (lf 663629) (lf 663629)) (node (lf 860209) (lf 1071946878649925664) (lf 860209) (lf 860209))) (node (node (lf 1286173) (lf 918841538044854318) (lf 1286173) (lf 1286173)) (node (lf 4362543159) (lf 7822239236948668891180) (lf 4362543159) (lf 4362543159)) (node (lf 6510288983) (lf 1071953478740197424) (lf 6510288983) (lf 6510288983)) (node (lf 134156258083004) (lf 882802289893998640) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 96218610196615) (lf 1008918479804039244) (lf 96218610196615) (lf 96218610196615)) (node (lf 8523341855) (lf 7822284277342989189172) (lf 8523341855) (lf 8523341855)) (node (lf 6510321697) (lf 5905842184) (lf 6510321697) (lf 6510321697)) (lf 3408175))) (node (node (node (lf 24740957888523) (lf 3482023) (lf 24740957888523) (lf 24740957888523)) (node (lf 26941189316623) (lf 7896125283639350624284) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044949476249747652) (lf 107762541953032) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638241449) (lf 8560027921910960783380) (lf 15638241449) (lf 15638241449))) (node (node (lf 5838659591) (lf 900827138461597726) (lf 5838659591) (lf 5838659591)) (node (lf 101716973740197) (lf 9371900839435329765406) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 1071941933532561430) (lf 14430134419) (lf 14430134419)) (node (lf 13724904574675183108148) (lf 1044936275599491104) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 86441664234464075638292494) (lf 963877534721294388) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 864792845495992488) (lf 9371864818334892130348) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 104576584825608356753915930) (lf 1071964473856475204) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3293443) (lf 8781713125362212110384) (lf 3293443) (lf 3293443))) (node (node (lf 31338833174537) (lf 1144037461594194016) (lf 31338833174537) (lf 31338833174537)) (node (lf 4362477601) (lf 9371954894725486215220) (lf 4362477601) (lf 4362477601)) (node (lf 942187) (lf 1044931877552914440) (lf 942187) (lf 942187)) (lf 3359035)))) (node (node (node (node (lf 1335443) (lf 3375437) (lf 1335443) (lf 1335443)) (node (lf 128105521225897) (lf 8264898035527627112476) (lf 128105521225897) (lf 128105521225897)) (node (lf 97926681079912863791333380) (lf 7822320312737077985344) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 1098987168514752520) (lf 7047258149) (lf 7047258149))) (node (node (lf 10671480967) (lf 711654507528044572) (lf 10671480967) (lf 10671480967)) (node (lf 8781442908838841073806) (lf 6715389548831227346974) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827885064449117683724) (lf 85221547114508) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1957999) (lf 891795194289324054) (lf 1957999) (lf 1957999))) (node (node (lf 2214780937) (lf 963877533915988008) (lf 2214780937) (lf 2214780937)) (node (lf 65424633159703) (lf 7822284270745919422504) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653364884) (lf 747687708499165220) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880279) (lf 1071986461069115424) (lf 16577880279) (lf 16577880279))) (node (node (lf 319523) (lf 900825483422752832) (lf 319523) (lf 319523)) (node (lf 855787295240175770) (lf 7527136368864564609070) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101305037) (lf 1062977065811017832) (lf 15101305037) (lf 15101305037)) (node (lf 3391773) (lf 1062957271447437380) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3539285) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416805) (lf 8264925057125391384604) (lf 59926672416805) (lf 59926672416805)) (node (lf 963880284776317062) (lf 9371864833728054919240) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9003074085041038983332) (lf 8707601870102859120652) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 82814444134824463330082835) (lf 900827138327379996) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 106114751783085) (lf 7084360459103108497438) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449747471) (lf 1071941932995690510) (lf 7449747471) (lf 7449747471)) (node (lf 909417) (lf 891795195497594902) (lf 909417) (lf 909417))) (node (node (lf 10330428900450144256008) (lf 963864889196724268) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 135801968320663) (lf 9371954888128416448552) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 91269867700262) (lf 135804653068487) (lf 135804653068487)) (node (lf 16510779624) (lf 936838888352776228) (lf 16510779624) (lf 16510779624))) (node (node (lf 8412526040113757855906) (lf 918844280247222339) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1548461) (lf 9371900848231422787630) (lf 1548461) (lf 1548461)) (node (lf 6376054815) (lf 1071938082556772360) (lf 6376054815) (lf 6376054815)) (node (lf 3326245) (lf 1071984262045827160) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 13355901063) (lf 13355901063)) (node (lf 130304812916909) (lf 9371765730346996776988) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535120437257) (lf 107762542403652) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 882786895388737556) (lf 16040911047) (lf 16040911047))) (node (node (lf 117110136348821) (lf 774708756708950046) (lf 117110136348821) (lf 117110136348821)) (node (lf 16308953267) (lf 7896071241543333707806) (lf 16308953267) (lf 16308953267)) (node (lf 6510223437) (lf 1071941933398343700) (lf 6510223437) (lf 6510223437)) (node (lf 7986913395) (lf 936839987327189024) (lf 7986913395) (lf 7986913395))) (node (node (lf 85837127663781805736280076) (lf 1008913530592428078) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 3825639465) (lf 7379562415175108132908) (lf 3825639465) (lf 3825639465)) (node (lf 5973385289) (lf 891813891691561016) (lf 5973385289) (lf 5973385289)) (node (lf 140204243271902) (lf 891809489148756016) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 8486322024707362447522) (lf 963886881576763476) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 17114341567) (lf 7527172400960118521908) (lf 17114341567) (lf 17114341567)) (node (lf 6510223393) (lf 792723697592205320) (lf 6510223393) (lf 6510223393)) (lf 3522863))) (node (node (node (lf 11610988683) (lf 3252619) (lf 11610988683) (lf 11610988683)) (node (lf 34637770711055) (lf 8265096193911231774748) (lf 34637770711055) (lf 34637770711055)) (node (lf 127557309112518) (lf 127553751547912) (lf 127557309112518) (lf 127557309112518)) (node (lf 109412288176133265261412394) (lf 8781397857995132813332) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 100615985488019) (lf 963859941058854942) (lf 100615985488019) (lf 100615985488019)) (node (lf 103916265447589) (lf 6420241649148895789096) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135158341) (lf 91269867290656) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662549) (lf 936856480001851424) (lf 16443662549) (lf 16443662549))) (node (node (lf 855771350710796430) (lf 1144013269854871604) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1007677) (lf 8265105209906579554348) (lf 1007677) (lf 1007677)) (node (lf 1810587) (lf 108862053744710) (lf 1810587) (lf 1810587)) (node (lf 3482023) (lf 882806687940509752) (lf 3482023) (lf 3482023))) (node (node (lf 26940786647049) (lf 6346391615862070296604) (lf 26940786647049) (lf 26940786647049)) (node (lf 869299194305118384) (lf 7896071254737473241142) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990885) (lf 891813885987192840) (lf 1990885) (lf 1990885)) (lf 3506491))))) (node (node (node (node (node (lf 1106053) (lf 3440961) (lf 1106053) (lf 1106053)) (node (lf 31339370061833) (lf 7379409283991684235292) (lf 31339370061833) (lf 31339370061833)) (node (lf 1597507) (lf 8265042165009354391606) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 936856480001851400) (lf 1892547) (lf 1892547))) (node (node (lf 11611119757) (lf 3219847) (lf 11611119757) (lf 11611119757)) (node (lf 97318524510375) (lf 6346436652957855711262) (lf 97318524510375) (lf 97318524510375)) (node (lf 15772262603) (lf 698136016963354636) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 9002803822876323872788) (lf 16040943787) (lf 16040943787))) (node (node (lf 118209782210711) (lf 1008913529518686238) (lf 118209782210711) (lf 118209782210711)) (node (lf 6936804533563976614036) (lf 7379481348182792060968) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632900) (lf 107760394469408) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547829) (lf 108857557303328) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214846493) (lf 954863187500105782) (lf 2214846493) (lf 2214846493)) (node (lf 94905178124558540946620442) (lf 7527082325669036064814) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728667) (lf 1107994370387132486) (lf 1728667) (lf 1728667)) (node (lf 3227913) (lf 8781587028970692018232) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409359877) (lf 3539277) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 7084324429206577840156) (lf 1400875) (lf 1400875)) (node (lf 117111747289221) (lf 7896125303430559924288) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 130849266401288) (lf 6778560549) (lf 6778560549))) (node (node (lf 783713206178758790) (lf 878297595318222876) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 26941189365801) (lf 8264916051025648255006) (lf 26941189365801) (lf 26941189365801)) (node (lf 130305886871693) (lf 698140415144149006) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523735087) (lf 1107967979624333334) (lf 8523735087) (lf 8523735087))) (node (node (lf 5973155863) (lf 1144006672785104936) (lf 5973155863) (lf 5973155863)) (node (lf 101717107957927) (lf 7896107275837910876200) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254343) (lf 90170356072484) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577781975) (lf 747687704002871332) (lf 16577781975) (lf 16577781975))) (node (node (lf 1351717) (lf 954868679756505152) (lf 1351717) (lf 1351717)) (node (lf 4094074925) (lf 7527172397661583638574) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 1099009161364930670) (lf 14832803997) (lf 14832803997)) (node (lf 3359007) (lf 8781713136357328388164) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1543577607) (lf 3490135) (lf 1543577607) (lf 1543577607)) (node (lf 90673421238059478307651596) (lf 7527082315773431414812) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535120453701) (lf 9371954905720602493000) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986864231) (lf 1107963581577822222) (lf 7986864231) (lf 7986864231))) (node (node (lf 14161207443) (lf 963859940924637212) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766697) (lf 8264952079822667284510) (lf 106114751766697) (lf 106114751766697)) (node (lf 12322920488879407054918) (lf 738675560972320788) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 7449747505) (lf 9003083047152732979222) (lf 7449747505) (lf 7449747505))) (node (node (lf 237595) (lf 1144008871808360492) (lf 237595) (lf 237595)) (node (lf 9076653869361651826838) (lf 6715425585324827770924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108003719927611542) (lf 828759098861748272) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007731) (lf 8781442903887011250214) (lf 1007731) (lf 1007731))) (node (node (lf 30239724216359) (lf 1008916280780783688) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592287) (lf 7527091336166825705524) (lf 4362592287) (lf 4362592287)) (node (lf 17114603743) (lf 90162369658888) (lf 17114603743) (lf 17114603743)) (lf 3375405))) (node (node (node (lf 1006739467) (lf 3211625) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 8265006121918684200988) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729796874249) (lf 85222083428360) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 1071938082556870676) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7822230220957683957892) (lf 819741998096760862) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339638464533) (lf 7896107270340352737310) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159329734856) (lf 792718756635082774) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577880275) (lf 936845484885409824) (lf 16577880275) (lf 16577880275))) (node (node (lf 990878240020267148) (lf 864790088998453300) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115288719529) (lf 9371810775139363586092) (lf 106115288719529) (lf 106115288719529)) (node (lf 1007709) (lf 1107986673805738040) (lf 1007709) (lf 1007709)) (node (lf 1040481) (lf 1044931877553242160) (lf 1040481) (lf 1040481))) (node (node (lf 26940786663461) (lf 1144030862041055299) (lf 26940786663461) (lf 26940786663461)) (node (lf 17114325167) (lf 8265060178308352278580) (lf 17114325167) (lf 17114325167)) (node (lf 123709958095056) (lf 1062939679260966920) (lf 123709958095056) (lf 123709958095056)) (lf 3473717)))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1597573) (lf 1597573)) (node (lf 128104447402149) (lf 8264852999531353325596) (lf 128104447402149) (lf 128104447402149)) (node (lf 680003) (lf 9371864823832450269238) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 1071964470836232200) (lf 1925283) (lf 1925283))) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 131403519221927) (lf 7379454321087469649950) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928820162629) (lf 738675560435449868) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429720636300764741676) (lf 1044916484390453268) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 963870385950048390) (lf 774711505823563816) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9002857884217955877012) (lf 8264952085320225423400) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726246480931749908) (lf 114357464334368) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443416757) (lf 1071971067906097184) (lf 16443416757) (lf 16443416757))) (node (node (lf 6509830175) (lf 963877534855512118) (lf 6509830175) (lf 6509830175)) (node (lf 1548443) (lf 9371756733043346669614) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 1071971067906097179) (lf 6510321749) (lf 6510321749)) (node (lf 3424531) (lf 891820484265033796) (lf 3424531) (lf 3424531)))) (node (node (node (lf 4630618117) (lf 3457359) (lf 4630618117) (lf 4630618117)) (node (lf 11611234443) (lf 9371720694350722990108) (lf 11611234443) (lf 11611234443)) (node (lf 8412670170696942895236) (lf 8265096213702441074752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 1071984262045827080) (lf 15638241445) (lf 15638241445))) (node (node (lf 14027202701) (lf 819740898585133084) (lf 14027202701) (lf 14027202701)) (node (lf 3288719401) (lf 7084333437505344225310) (lf 3288719401) (lf 3288719401)) (node (lf 130306155323533) (lf 828747553117241358) (lf 130306155323533) (lf 130306155323533)) (node (lf 1144045712696983726) (lf 8781397859094644441110) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3825377289) (lf 864785690951942188) (lf 3825377289) (lf 3825377289)) (node (lf 105015777091735) (lf 8265060171711282511912) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426780905495) (lf 1071946881670430756) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421687) (lf 828752497295687716) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 88255274414891845003001860) (lf 963877535526600768) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559213) (lf 9371846805035894243374) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 76971719622664) (lf 1826911) (lf 1826911)) (node (lf 3490079) (lf 1071965570348023878) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617434119) (lf 3440987) (lf 2617434119) (lf 2617434119)) (node (lf 97318390292621) (lf 9371756723147742019612) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933703852103) (lf 8265105227498765598796) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798631) (lf 6124994653782087483412) (lf 7986798631) (lf 7986798631))) (node (node (lf 5704491029) (lf 1008892084880957468) (lf 5704491029) (lf 5704491029)) (node (lf 864788446912544936) (lf 7527091324072197799966) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12322920488879004368910) (lf 882790749048438804) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 893009) (lf 936838887815544864) (lf 893009) (lf 893009))) (node (node (lf 1302683) (lf 900815593925050414) (lf 1302683) (lf 1302683)) (node (lf 31339772813353) (lf 9371756731943835041836) (lf 31339772813353) (lf 31339772813353)) (node (lf 48934106603593) (lf 96767425839152) (lf 48934106603593) (lf 48934106603593)) (node (lf 16376496316) (lf 1044926379995103270) (lf 16376496316) (lf 16376496316))) (node (node (lf 88859811084653856798556166) (lf 963882476215304259) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8523341879) (lf 9371765743541136310324) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 107756703186952) (lf 17114587295) (lf 17114587295)) (lf 3506477))) (node (node (node (lf 11476787339) (lf 3244397) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488437388) (lf 8265042150715703230492) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595147973) (lf 91269867290632) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257865) (lf 6493992585651732906004) (lf 15638257865) (lf 15638257865))) (node (node (lf 5838659603) (lf 878307491057238046) (lf 5838659603) (lf 5838659603)) (node (lf 93091568025198314593337380) (lf 8265060166213724373022) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309199059) (lf 936833944711200790) (lf 16309199059) (lf 16309199059)) (node (lf 1675403390463279188) (lf 1071953475719790624) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1302559) (lf 954862082686738484) (lf 1302559) (lf 1302559)) (node (lf 12953526453) (lf 9371846803936382615596) (lf 12953526453) (lf 12953526453)) (node (lf 680011) (lf 107762542116932) (lf 680011) (lf 680011)) (node (lf 3187075) (lf 8781695110963702595632) (lf 3187075) (lf 3187075))) (node (node (lf 31339370061863) (lf 1008923977362178134) (lf 31339370061863) (lf 31339370061863)) (node (lf 4362592289) (lf 9371900851529957670964) (lf 4362592289) (lf 4362592289)) (node (lf 942181) (lf 891809487940616200) (lf 942181) (lf 942181)) (lf 3408183)))) (node (node (node (node (lf 1597575) (lf 3293511) (lf 1597575) (lf 1597575)) (node (lf 101716705222821) (lf 7084306414808068325404) (lf 101716705222821) (lf 101716705222821)) (node (lf 1728707) (lf 9371909859828724056118) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 1044943972181000200) (lf 1876069) (lf 1876069))) (node (node (lf 9961448981879698046982) (lf 3539327) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 131403384938639) (lf 9371702681051725103134) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 882790748511567884) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676909) (lf 738672804677025814) (lf 15906676909) (lf 15906676909))) (node (node (lf 1543675913) (lf 900827139132686376) (lf 1543675913) (lf 1543675913)) (node (lf 65424767508519) (lf 7896026211044618059816) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470204565) (lf 130852286480416) (lf 134704470204565) (lf 134704470204565)) (node (lf 13798700558169410289718) (lf 135247849783328) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 53330676293661) (lf 1144014371850010678) (lf 53330676293661) (lf 53330676293661)) (node (lf 1466539) (lf 8264961095818015064110) (lf 1466539) (lf 1466539)) (node (lf 6241820701) (lf 130852286480472) (lf 6241820701) (lf 6241820701)) (node (lf 3490073) (lf 936856480538820676) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074117765) (lf 3424597) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 7527055294175667142684) (lf 1417261) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 9371954901322555981888) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 666609712812425228) (lf 16443547845) (lf 16443547845))) (node (node (lf 13960085644) (lf 878307490923020316) (lf 13960085644) (lf 13960085644)) (node (lf 4362477613) (lf 8264925058224903012382) (lf 4362477613) (lf 4362477613)) (node (lf 8707854107422429315212) (lf 85221681332238) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976937) (lf 8781478923887937257494) (lf 7449976937) (lf 7449976937))) (node (node (lf 5972959241) (lf 918828892922937388) (lf 5972959241) (lf 5972959241)) (node (lf 135802102669463) (lf 9371900844932887904296) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215052822) (lf 882796796832153638) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577896633) (lf 882795692824231972) (lf 16577896633) (lf 16577896633))) (node (node (lf 125906229502117) (lf 1144019869408149568) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058205) (lf 9371864819434403758126) (lf 12685058205) (lf 12685058205)) (node (lf 6510338079) (lf 828743699054886920) (lf 6510338079) (lf 6510338079)) (node (lf 3227941) (lf 8781713137456840015942) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 11208351879) (lf 11208351879)) (node (lf 103915728511141) (lf 7822239228152575868956) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259986953) (lf 9371954912317672259668) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 747678904554356756) (lf 15638257863) (lf 15638257863))) (node (node (lf 117108525670547) (lf 1144021518205829148) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170899) (lf 7379562407478526738462) (lf 12148170899) (lf 12148170899)) (node (lf 663625) (lf 1044920335634071572) (lf 663625) (lf 663625)) (node (lf 7047094321) (lf 1107975676205760544) (lf 7047094321) (lf 7047094321))) (node (node (lf 85835946946058649289785356) (lf 954858784151855150) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 3825655849) (lf 7896026213243641315372) (lf 3825655849) (lf 3825655849)) (node (lf 5973401673) (lf 1098975076504469552) (lf 5973401673) (lf 5973401673)) (node (lf 2089087) (lf 8560172052492199690288) (lf 2089087) (lf 2089087))) (node (node (lf 100617059360903) (lf 1144026463994478659) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575607) (lf 7896071253637961613364) (lf 12953575607) (lf 12953575607)) (node (lf 6510288977) (lf 127550328406024) (lf 6510288977) (lf 6510288977)) (lf 3440943))) (node (node (node (lf 24740957888517) (lf 3277173) (lf 24740957888517) (lf 24740957888517)) (node (lf 61026184060967) (lf 8265060165114212745244) (lf 61026184060967) (lf 61026184060967)) (node (lf 114362699792580) (lf 108862053597192) (lf 114362699792580) (lf 114362699792580)) (node (lf 15638012073) (lf 8707601874500905631764) (lf 15638012073) (lf 15638012073))) (node (node (lf 5838921751) (lf 918821190502998046) (lf 5838921751) (lf 5838921751)) (node (lf 99517816152213) (lf 8265105202209998159902) (lf 99517816152213) (lf 99517816152213)) (node (lf 8929188018558074372242) (lf 1098963531296833558) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1675403389523623988) (lf 1071957873766367264) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 86441664369572614550798358) (lf 1008905283517022260) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516157) (lf 7896161321232462676012) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 1098986071620747332) (lf 1827037) (lf 1827037)) (node (lf 3318163) (lf 9003083061446384140336) (lf 3318163) (lf 3318163))) (node (node (lf 57728185999399) (lf 1144037459110920259) (lf 57728185999399) (lf 57728185999399)) (node (lf 96716463925156082222497824) (lf 7379562420672666271798) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 106994141370981130044981282) (lf 1062946276330831880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391803)))) (node (node (node (node (lf 1597587) (lf 3391821) (lf 1597587) (lf 1597587)) (node (lf 828759099802173604) (lf 9371702679952213475356) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 97926681115941660810297348) (lf 7896107289032050409536) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 114355115524104) (lf 7315693637) (lf 7315693637))) (node (node (lf 11745222791) (lf 878288799225069596) (lf 11745222791) (lf 11745222791)) (node (lf 8781505959783715651726) (lf 7084324430306089467934) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947084) (lf 1044920335097200652) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909419) (lf 82469277925398) (lf 909419) (lf 909419))) (node (node (lf 3825475607) (lf 1008898686447255592) (lf 3825475607) (lf 3825475607)) (node (lf 93694038668630720082395158) (lf 7896071247040891846696) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098995421161226388) (lf 792723704772952100) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880247) (lf 1108015258624950304) (lf 16577880247) (lf 16577880247))) (node (node (lf 1351843) (lf 900827140743299136) (lf 1351843) (lf 1351843)) (node (lf 1548349) (lf 7822284274044454305838) (lf 1548349) (lf 1548349)) (node (lf 1843421) (lf 1071984265065775208) (lf 1843421) (lf 1843421)) (node (lf 3440925) (lf 1071964470836396100) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416781) (lf 9371729701549977747484) (lf 59926672416781) (lf 59926672416781)) (node (lf 1035937878814244998) (lf 8265096218100487585864) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 8707745985290935238668) (lf 1892455) (lf 1892455))) (node (node (lf 10134659219) (lf 918820090991370268) (lf 10134659219) (lf 10134659219)) (node (lf 11879702701) (lf 7379508364282998194206) (lf 11879702701) (lf 11879702701)) (node (lf 7449698375) (lf 1098963530759962638) (lf 7449698375) (lf 7449698375)) (node (lf 7449944145) (lf 936831191771381782) (lf 7449944145) (lf 7449944145))) (node (node (lf 10330573028833030750228) (lf 963864884029186092) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 7010591510958326464662) (lf 6715398563727063498796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 1044926383417786406) (lf 135804116066455) (lf 135804116066455)) (node (lf 135256306679992) (lf 1044925280483475492) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 8412490009117514285188) (lf 954873083104755784) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1548445) (lf 8265105211006091182126) (lf 1548445) (lf 1548445)) (node (lf 1040479) (lf 82465519747080) (lf 1040479) (lf 1040479)) (node (lf 3162407) (lf 1071986461069115480) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3162467) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577741) (lf 7379562406379015110684) (lf 130304007577741) (lf 130304007577741)) (node (lf 57730333745221) (lf 114359612170320) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911015) (lf 891794094777696276) (lf 16040911015) (lf 16040911015))) (node (node (lf 810733704834072708) (lf 878296495940796446) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8929043885775664726162) (lf 8265006123018195828766) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223433) (lf 85222217744406) (lf 6510223433) (lf 6510223433)) (node (lf 7986896979) (lf 91265370996768) (lf 7986896979) (lf 7986896979))) (node (node (lf 85837127663780156267462668) (lf 1144009973803499566) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362543145) (lf 7527136367765052981292) (lf 4362543145) (lf 4362543145)) (node (lf 6510288969) (lf 936849887965347896) (lf 6510288969) (lf 6510288969)) (node (lf 140204243271870) (lf 8560181059691454447664) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 8486285992611741450374) (lf 1008922875703066708) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819292335) (lf 7822320306140008218676) (lf 12819292335) (lf 12819292335)) (node (lf 106389051217826615441096736) (lf 882795691481792520) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3244337))) (node (node (node (lf 13758472331) (lf 3277175) (lf 13758472331) (lf 13758472331)) (node (lf 61026049777679) (lf 9371900838335818137628) (lf 61026049777679) (lf 61026049777679)) (node (lf 127557309112516) (lf 129752774836232) (lf 127557309112516) (lf 127557309112516)) (node (lf 16040960235) (lf 7231916391796985692180) (lf 16040960235) (lf 16040960235))) (node (node (lf 118208171532435) (lf 963857187447791646) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716973625493) (lf 7527046293573482151976) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610181) (lf 96767425511456) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662517) (lf 107758045659168) (lf 16443662517) (lf 16443662517))) (node (node (lf 999886538786652302) (lf 1144021519816441908) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 516147) (lf 9371909854331165917228) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 1044943975603830854) (lf 1827027) (lf 1827027)) (node (lf 3514795) (lf 8707746009480191049784) (lf 3514795) (lf 3514795))) (node (node (lf 57727649128485) (lf 6420178592157042720796) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115624304824) (lf 8265006136212335362102) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876163) (lf 101160975794184) (lf 1876163) (lf 1876163)) (lf 3522875))))) (node (node (node (node (node (lf 1138821) (lf 3547567) (lf 1138821) (lf 1138821)) (node (lf 57727649128457) (lf 7526983236581629083676) (lf 57727649128457) (lf 57727649128457)) (node (lf 565315) (lf 9371846809433940754486) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 107758045659144) (lf 1892515) (lf 1892515))) (node (node (lf 13758603405) (lf 3416479) (lf 13758603405) (lf 13758603405)) (node (lf 97318524510351) (lf 6420223629252828135454) (lf 97318524510351) (lf 97318524510351)) (node (lf 1053954476615417994) (lf 698139315498287116) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1071986469458493610) (lf 828743701202665492) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 819742003734659206) (lf 1144003926154002462) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9002857885867424759972) (lf 8264925063722461151272) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762089264516544363790356) (lf 108862053597216) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443416757) (lf 1044943972181000224) (lf 16443416757) (lf 16443416757))) (node (node (lf 35736342749213) (lf 954863182198366262) (lf 35736342749213) (lf 35736342749213)) (node (lf 1564861) (lf 7822230230848925761582) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 114359611883600) (lf 1663131) (lf 1663131)) (node (lf 3293449) (lf 1062950674377670712) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3359055) (lf 2483101701) (lf 2483101701)) (node (lf 3154485291) (lf 7379472334386467536924) (lf 3154485291) (lf 3154485291)) (node (lf 8412670172896167502018) (lf 8265060184905422045248) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 134148203937800) (lf 15906709733) (lf 15906709733))) (node (node (lf 11879440525) (lf 810737553593761820) (lf 11879440525) (lf 11879440525)) (node (lf 35737416622125) (lf 9371720695450234617886) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510062301381) (lf 738675560569667598) (lf 121510062301381) (lf 121510062301381)) (node (lf 140203773485231) (lf 6125057705276382412822) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2214764553) (lf 783720904101576748) (lf 2214764553) (lf 2214764553)) (node (lf 101717107957911) (lf 8265042157312772997160) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106488855) (lf 1044925283906158628) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781943) (lf 792723700276658212) (lf 16577781943) (lf 16577781943))) (node (node (lf 29140078370853) (lf 954870336271843392) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094074909) (lf 7822320302841473335342) (lf 4094074909) (lf 4094074909)) (node (lf 1810637) (lf 1108016360619688046) (lf 1810637) (lf 1810637)) (node (lf 3408159) (lf 936857580050448454) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617319431) (lf 3539287) (lf 2617319431) (lf 2617319431)) (node (lf 90673421238057828838834188) (lf 7822230220953321111580) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933166964805) (lf 7896161338824648720460) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927751) (lf 1044913185855569934) (lf 7449927751) (lf 7449927751))) (node (node (lf 7748434236364146507923) (lf 963856087936163868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686313) (lf 9371756724247253647390) (lf 11879686313) (lf 11879686313)) (node (lf 12322848423588385046542) (lf 747682760227078164) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 893033) (lf 747687700647411744) (lf 893033) (lf 893033))) (node (node (lf 253979) (lf 864786796906020910) (lf 253979) (lf 253979)) (node (lf 9076653868811560468630) (lf 7084360466799689891884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553853078) (lf 882802294390292528) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007723) (lf 8781478932684030279718) (lf 1007723) (lf 1007723))) (node (node (lf 30239724199943) (lf 1144024264971190339) (lf 30239724199943) (lf 30239724199943)) (node (lf 8523358271) (lf 7822239241346715402292) (lf 8523358271) (lf 8523358271)) (node (lf 15101321375) (lf 91262015504392) (lf 15101321375) (lf 15101321375)) (lf 3391789))) (node (node (node (lf 9597722763) (lf 3260777) (lf 9597722763) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 9371810766343270563868) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57730333745161) (lf 85222217662472) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 1098959680723746836) (lf 1908841) (lf 1908841))) (node (node (lf 954862087519248516) (lf 878301993499017246) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 64325255864357) (lf 8265042151815214858270) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 828747553654112278) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 96762929217568) (lf 16577880243) (lf 16577880243))) (node (node (lf 990895282651873428) (lf 878307492533633076) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953526455) (lf 7527172396562072010796) (lf 12953526455) (lf 12953526455)) (node (lf 778323) (lf 891820488761327684) (lf 778323) (lf 778323)) (node (lf 1040449) (lf 1062946276331159600) (lf 1040449) (lf 1040449))) (node (node (lf 31338833174565) (lf 1144030866671910996) (lf 31338833174565) (lf 31338833174565)) (node (lf 17114325151) (lf 9371864822732938641460) (lf 17114325151) (lf 17114325151)) (node (lf 15101313232) (lf 1071946878649925640) (lf 15101313232) (lf 15101313232)) (lf 3506485)))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 1138823) (lf 1138823)) (node (lf 101716705222823) (lf 9371657643955939688476) (lf 101716705222823) (lf 101716705222823)) (node (lf 1614019) (lf 7896161326730020814902) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 1098986069003108360) (lf 1990851) (lf 1990851))) (node (node (lf 3154239499) (lf 3441023) (lf 3154239499) (lf 3154239499)) (node (lf 131403519221903) (lf 7822176178857304195102) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388872717) (lf 747682759690207244) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726093) (lf 1062930883168370708) (lf 15906726093) (lf 15906726093))) (node (node (lf 963870386419851398) (lf 783718697226534947) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9002857885867424645268) (lf 9371756729744811786280) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400518164) (lf 10402594848) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023543) (lf 1107999865461932064) (lf 2023543) (lf 2023543))) (node (node (lf 53330676293663) (lf 1008906383028650038) (lf 53330676293663) (lf 53330676293663)) (node (lf 1564851) (lf 7084369475098456277038) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 1071971070926241872) (lf 6510321741) (lf 6510321741)) (node (lf 3375385) (lf 8560181070686570725444) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630683653) (lf 3539279) (lf 4630683653) (lf 4630683653)) (node (lf 15772000427) (lf 6715398554930970476572) (lf 15772000427) (lf 15772000427)) (node (lf 8412670172895966150788) (lf 9371900858127027437632) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 1099008059235991560) (lf 16443613413) (lf 16443613413))) (node (node (lf 11812323468) (lf 878301993364799516) (lf 11812323468) (lf 11812323468)) (node (lf 4362477615) (lf 7379481342685233922078) (lf 4362477615) (lf 4362477615)) (node (lf 130305886822541) (lf 882790748645785614) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407344877742) (lf 8707655918795945803798) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5972860937) (lf 878307491996762156) (lf 5972860937) (lf 5972860937)) (node (lf 135802505339063) (lf 9371864816135868874792) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151174) (lf 1098968479434702884) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310323383) (lf 8707691955289546227748) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 99517413531813) (lf 1008911880586788928) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559197) (lf 7822338317239982850094) (lf 12953559197) (lf 12953559197)) (node (lf 6510338135) (lf 675621309442588680) (lf 6510338135) (lf 6510338135)) (node (lf 3522847) (lf 1098987168514900038) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764917767) (lf 3473755) (lf 4764917767) (lf 4764917767)) (node (lf 130304007577771) (lf 7084369465202851627036) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535120453641) (lf 9371909871923351961676) (lf 44535120453641) (lf 44535120453641)) (node (lf 6912794663) (lf 6493929535256949604372) (lf 6912794663) (lf 6912794663))) (node (node (lf 5704687637) (lf 1008913529384468508) (lf 5704687637) (lf 5704687637)) (node (lf 1466419) (lf 7822239229252087496734) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 891797948303196180) (lf 1712209) (lf 1712209)) (node (lf 892977) (lf 90165859352608) (lf 892977) (lf 892977))) (node (node (lf 1269907) (lf 900815587818102830) (lf 1269907) (lf 1269907)) (node (lf 3825655861) (lf 7084369473998944649260) (lf 3825655861) (lf 3825655861)) (node (lf 5973401685) (lf 1044931880975925296) (lf 5973401685) (lf 5973401685)) (node (lf 16376365244) (lf 8781478938181588418608) (lf 16376365244) (lf 16376365244))) (node (node (lf 88859811120682653817520134) (lf 963882483530252364) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228243487) (lf 7379562419573154644020) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 108856349032456) (lf 1843297) (lf 1843297)) (lf 3522861))) (node (node (node (lf 7453250302387237781643) (lf 3285391) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 9371846795140289593372) (lf 1433647) (lf 1433647)) (node (lf 128107132035271) (lf 96767425511432) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257833) (lf 6789140490831622602772) (lf 15638257833) (lf 15638257833))) (node (node (lf 3691241495) (lf 900809546275553310) (lf 3691241495) (lf 3691241495)) (node (lf 93091568025198314593337364) (lf 9371864810638310735902) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 85222218203158) (lf 14295916691) (lf 14295916691)) (node (lf 1675403390463279156) (lf 1107982273275625504) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 18144022421519) (lf 963869287243235380) (lf 18144022421519) (lf 18144022421519)) (node (lf 12416622761) (lf 7822338316140471222316) (lf 12416622761) (lf 12416622761)) (node (lf 1007699) (lf 1044942876092203076) (lf 1007699) (lf 1007699)) (node (lf 3195139) (lf 9003056039848619868208) (lf 3195139) (lf 3195139))) (node (node (lf 26940786663433) (lf 1144031961552699459) (lf 26940786663433) (lf 26940786663433)) (node (lf 4362543153) (lf 8265105214304626065460) (lf 4362543153) (lf 4362543153)) (node (lf 843843) (lf 936845484885409800) (lf 843843) (lf 843843)) (lf 3424567)))) (node (node (node (node (lf 1204363) (lf 3342663) (lf 1204363) (lf 1204363)) (node (lf 128104984289445) (lf 7379454319987958022172) (lf 128104984289445) (lf 128104984289445)) (node (lf 1613893) (lf 9371954895824997842998) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 1062958370958917640) (lf 7852597349) (lf 7852597349))) (node (node (lf 10671480971) (lf 139651063988259) (lf 10671480971) (lf 10671480971)) (node (lf 7010555477762724118670) (lf 6420241643651337650206) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114947140) (lf 891797947766325260) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906480301) (lf 792716001010778134) (lf 15906480301) (lf 15906480301))) (node (node (lf 3825393685) (lf 954855490918711336) (lf 3825393685) (lf 3825393685)) (node (lf 65424767508503) (lf 8264961092519480180776) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653364932) (lf 134150821412896) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 113039213249465437307715638) (lf 1071984262045827104) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 6510092321) (lf 1144014369366499382) (lf 6510092321) (lf 6510092321)) (node (lf 1466523) (lf 9371765740242601426990) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 134150821412952) (lf 6241755165) (lf 6241755165)) (node (lf 3522841) (lf 8707800059272789360708) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221601413) (lf 3473749) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 7822203199355556839452) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023060679) (lf 7822338331533634011208) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547813) (lf 1071933684510359564) (lf 16443547813) (lf 16443547813))) (node (node (lf 1204243) (lf 900809546141335580) (lf 1204243) (lf 1204243)) (node (lf 4362477609) (lf 9371729702649489375262) (lf 4362477609) (lf 4362477609)) (node (lf 7449747527) (lf 1044920335231418382) (lf 7449747527) (lf 7449747527)) (node (lf 909421) (lf 882787996242837526) (lf 909421) (lf 909421))) (node (node (lf 5973155873) (lf 918841537910636588) (lf 5973155873) (lf 5973155873)) (node (lf 100617327796375) (lf 8265105207707556298792) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038389123694614) (lf 891803996086911014) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577798329) (lf 8707745998485074772004) (lf 16577798329) (lf 16577798329))) (node (node (lf 125905692565637) (lf 1144019866924638272) (lf 125905692565637) (lf 125905692565637)) (node (lf 1548469) (lf 7896161322331974303790) (lf 1548469) (lf 1548469)) (node (lf 778327) (lf 81369766199304) (lf 778327) (lf 778327)) (node (lf 3260709) (lf 1071971067906162768) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355835527) (lf 3408225) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577765) (lf 7896026204447548293148) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933703852101) (lf 9371954913417183887446) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257831) (lf 792714901499150356) (lf 15638257831) (lf 15638257831))) (node (node (lf 99516339626117) (lf 756694358199435294) (lf 99516339626117) (lf 99516339626117)) (node (lf 16308936883) (lf 7527136360068471586846) (lf 16308936883) (lf 16308936883)) (node (lf 794705) (lf 1062934734143586324) (lf 794705) (lf 794705)) (node (lf 663601) (lf 792724797103849504) (lf 663601) (lf 663601))) (node (node (lf 85837127537679366701088780) (lf 1008901984982138926) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35737953542185) (lf 8264961094718503436332) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287332425) (lf 1107982275759226928) (lf 53332287332425) (lf 53332287332425)) (node (lf 8523800687) (lf 8707746005082144538672) (lf 8523800687) (lf 8523800687))) (node (node (lf 127005875364007) (lf 1144026468625399884) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575599) (lf 8265006135112823734324) (lf 12953575599) (lf 12953575599)) (node (lf 53332287299617) (lf 130849265942536) (lf 53332287299617) (lf 53332287299617)) (lf 3457327))) (node (node (node (lf 42334217805837) (lf 3309941) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026184060943) (lf 9371864809538799108124) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044949476249747652) (lf 114359611817992) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1049465172316979368) (lf 8781388850795878055956) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 30238650327059) (lf 954852741804097566) (lf 30238650327059) (lf 30238650327059)) (node (lf 134702322573477) (lf 9371909846634584522782) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 1107970730551590934) (lf 1744981) (lf 1744981)) (node (lf 2007283) (lf 1107986671322202144) (lf 2007283) (lf 2007283))) (node (node (lf 86441664369572614550798350) (lf 1008905279020490804) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 499763) (lf 8265096202707324796972) (lf 499763) (lf 499763)) (node (lf 1810643) (lf 1107993270875504708) (lf 1810643) (lf 1810643)) (node (lf 3350935) (lf 7305793459875714990136) (lf 3350935) (lf 3350935))) (node (node (lf 57727112241161) (lf 1144037463741677664) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691389105) (lf 7527136373262611120182) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892581) (lf 1071953475719790600) (lf 1892581) (lf 1892581)) (lf 3440955)))) (node (node (node (node (lf 7158066364012550996100) (lf 3440973) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044931881915957412) (lf 6420241642551826022428) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 97926681115943859833552900) (lf 8265042170506912530496) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 1071971067906097160) (lf 7315693605) (lf 7315693605))) (node (node (lf 11745353871) (lf 756694358065217564) (lf 11745353871) (lf 11745353871)) (node (lf 8781505959783715618958) (lf 7379472335485979164702) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939107644646129676) (lf 1062934733606715404) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1040495) (lf 1044917583901622294) (lf 1040495) (lf 1040495))) (node (node (lf 5972959255) (lf 1008898681950724136) (lf 5972959255) (lf 5972959255)) (node (lf 93696104730989123407855638) (lf 8265006128515753967656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 828752501791981604) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783975) (lf 1099009158747635744) (lf 17114783975) (lf 17114783975))) (node (node (lf 1368227) (lf 918839882200670272) (lf 1368227) (lf 1368227)) (node (lf 4362575925) (lf 7896071250339426730030) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 1099005862830047336) (lf 15101304989) (lf 15101304989)) (node (lf 3473693) (lf 1098986069003272260) (lf 3473693) (lf 3473693)))) (node (node (node (lf 882795696851353733) (lf 3408215) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 59926403915789) (lf 6715425576528734748700) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486466154191170060422) (lf 9371900862525073948744) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944167) (lf 891789697939456012) (lf 7449944167) (lf 7449944167))) (node (node (lf 12013707411) (lf 954852741669879836) (lf 12013707411) (lf 12013707411)) (node (lf 106114751783081) (lf 7527082316872943042590) (lf 106114751783081) (lf 106114751783081)) (node (lf 5033746447) (lf 1107970730014720014) (lf 5033746447) (lf 5033746447)) (node (lf 7449944113) (lf 8781587010278994346006) (lf 7449944113) (lf 7449944113))) (node (node (lf 10330573028832359645192) (lf 1008900885470511148) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 9076653869361651925158) (lf 7379481350381815316524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951430) (lf 1062940781927301158) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16510779576) (lf 1062939679261392932) (lf 16510779576) (lf 16510779576))) (node (node (lf 8412526037914533249156) (lf 954873077803057219) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564735) (lf 9371909855430677545006) (lf 1564735) (lf 1564735)) (node (lf 778271) (lf 82469277843464) (lf 778271) (lf 778271)) (node (lf 3211559) (lf 1108015258624950360) (lf 3211559) (lf 3211559)))) (node (node (node (lf 891803995751956615) (lf 3195235) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 130304812884133) (lf 7527136358968959959068) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933166948361) (lf 130852286586990) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781959) (lf 936830091722489876) (lf 16577781959) (lf 16577781959))) (node (node (lf 954848892909928580) (lf 810737553727979550) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1482805) (lf 9371810767442782191646) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 82471626735638) (lf 14027432137) (lf 14027432137)) (node (lf 16577896691) (lf 1044926379994693664) (lf 16577896691) (lf 16577896691))) (node (node (lf 103914386137229) (lf 1144009971319988270) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115288719541) (lf 7822284272944942678060) (lf 106115288719541) (lf 106115288719541)) (node (lf 778333) (lf 101165472350264) (lf 778333) (lf 778333)) (node (lf 140204243140798) (lf 8707755012281399296048) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 8486322021408760414342) (lf 1008922871206674499) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819292319) (lf 8265042163909842763828) (lf 12819292319) (lf 12819292319)) (node (lf 123709958095056) (lf 891802890870751240) (lf 123709958095056) (lf 123709958095056)) (lf 3375413))) (node (node (node (lf 10537246853) (lf 3309943) (lf 10537246853) (lf 10537246853)) (node (lf 91276186993368266130636814) (lf 8265105201110486532124) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1663051) (lf 130852286480392) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 792714904183635988) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782145171) (lf 963877533244899358) (lf 118209782145171) (lf 118209782145171)) (node (lf 134702591025317) (lf 8264916056523206393896) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972254741) (lf 101165472088096) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007269) (lf 1071964470836232224) (lf 2007269) (lf 2007269))) (node (node (lf 999903581552459926) (lf 864791194952532022) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 516139) (lf 9371954890327439704108) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 1062958374113345606) (lf 1827019) (lf 1827019)) (node (lf 3547567) (lf 8781532985775163473976) (lf 3547567) (lf 3547567))) (node (node (lf 31338833158153) (lf 6641539521041959993372) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115624304816) (lf 9371810780636921724982) (lf 106115624304816) (lf 106115624304816)) (node (lf 1876131) (lf 1062950674377408520) (lf 1876131) (lf 1876131)) (lf 3350935))))) (node (node (node (node (node (lf 1204357) (lf 3195205) (lf 1204357) (lf 1204357)) (node (lf 57728185999369) (lf 7822131141761518780444) (lf 57728185999369) (lf 57728185999369)) (node (lf 581699) (lf 7896125297933001785398) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 1044942872669356040) (lf 1990891) (lf 1990891))) (node (node (lf 13758734477) (lf 3359103) (lf 13758734477) (lf 13758734477)) (node (lf 105015240155303) (lf 6641584558137745408030) (lf 105015240155303) (lf 105015240155303)) (node (lf 1679437) (lf 698140415009931276) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 8781478922788425629716) (lf 1941613) (lf 1941613))) (node (node (lf 963857191810515078) (lf 1144001175226966046) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9002857885867424759956) (lf 9371729708147047514152) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632852) (lf 108859906113568) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443547861) (lf 1107994367903711264) (lf 16443547861) (lf 16443547861))) (node (node (lf 53328528793629) (lf 954870335600754742) (lf 53328528793629) (lf 53328528793629)) (node (lf 1548467) (lf 7896017207143898185774) (lf 1548467) (lf 1548467)) (node (lf 999920077649821850) (lf 1044949473161969744) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3326217) (lf 1071957873766629432) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3408207) (lf 4630585349) (lf 4630585349)) (node (lf 3020251147) (lf 7895981168451274506268) (lf 3020251147) (lf 3020251147)) (node (lf 7822338331541218279556) (lf 9371864829330008408128) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 135247849783304) (lf 16443580645) (lf 16443580645))) (node (node (lf 14026924173) (lf 810733699330375708) (lf 14026924173) (lf 14026924173)) (node (lf 3288719405) (lf 6641611579735509680158) (lf 3288719405) (lf 3288719405)) (node (lf 130306155323589) (lf 747682759824424974) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773452463) (lf 738672808166719510) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3825475605) (lf 878297596391964716) (lf 3825475605) (lf 3825475605)) (node (lf 135802102669491) (lf 9371846801737359360040) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426915254295) (lf 1062939682415673380) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577650871) (lf 8781442902787499622436) (lf 16577650871) (lf 16577650871))) (node (node (lf 29140078338053) (lf 963875884313002048) (lf 29140078338053) (lf 29140078338053)) (node (lf 4094009373) (lf 7896107279136445759534) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 1108019659154571380) (lf 14832738461) (lf 14832738461)) (node (lf 3440927) (lf 1044943972181147718) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764803079) (lf 3359067) (lf 4764803079) (lf 4764803079)) (node (lf 90673421238059478307602444) (lf 7896017197248293535772) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729259987013) (lf 8265096220299510841420) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 675621310113693716) (lf 7449927719) (lf 7449927719))) (node (node (lf 1220629) (lf 963877533110681628) (lf 1220629) (lf 1220629)) (node (lf 12953460909) (lf 7084369466302363254814) (lf 12953460909) (lf 12953460909)) (node (lf 12322920488879407054862) (lf 792718756500865044) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7315726417) (lf 792723697592205344) (lf 7315726417) (lf 7315726417))) (node (node (lf 221203) (lf 864786790463569966) (lf 221203) (lf 221203)) (node (lf 1515577) (lf 7896017206044386557996) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 891809493645049904) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443613405) (lf 882796792335859750) (lf 16443613405) (lf 16443613405))) (node (node (lf 56628540203047) (lf 1144024269602144328) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228309039) (lf 7896026217641687826484) (lf 4228309039) (lf 4228309039)) (node (lf 17114587351) (lf 96760244731912) (lf 17114587351) (lf 17114587351)) (lf 3440941))) (node (node (node (lf 11476770955) (lf 3309929) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488486540) (lf 7822320292945868685340) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 99135754527527676485877768) (lf 10402136072) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047028777) (lf 1107966880112705556) (lf 7047028777) (lf 7047028777))) (node (node (lf 1237015) (lf 864780749256523806) (lf 1237015) (lf 1237015)) (node (lf 64324987297813) (lf 9371846796239801221150) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 882790749182656534) (lf 5839167571) (lf 5839167571)) (node (lf 1108019665060905138) (lf 1044931877552914464) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 990895282651873420) (lf 900827139937992756) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12416639145) (lf 7896107278036934131756) (lf 12416639145) (lf 12416639145)) (node (lf 778315) (lf 936856485035114564) (lf 778315) (lf 778315)) (node (lf 794689) (lf 1071953475720118320) (lf 794689) (lf 794689))) (node (node (lf 22542605918217) (lf 1008923975214694486) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581121) (lf 7896161325630509187124) (lf 1581121) (lf 1581121)) (node (lf 15101296848) (lf 91265370996744) (lf 15101296848) (lf 15101296848)) (lf 3522869)))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 1204359) (lf 1204359)) (node (lf 128104984289447) (lf 6346436651858344083484) (lf 128104984289447) (lf 128104984289447)) (node (lf 1630403) (lf 9371900852629469298742) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 936857579513495560) (lf 1990819) (lf 1990819))) (node (node (lf 3154239495) (lf 3473791) (lf 3154239495) (lf 3154239495)) (node (lf 131403384971431) (lf 7895963155152276619294) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162573) (lf 792718755963994124) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726061) (lf 1071938082557329428) (lf 15906726061) (lf 15906726061))) (node (node (lf 7896026205551422750854) (lf 878300894658461736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 7379517376979811090472) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 127553751547936) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975031351) (lf 127550328864800) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 4362346525) (lf 1008906378532118582) (lf 4362346525) (lf 4362346525)) (node (lf 1564843) (lf 7379517380278345973806) (lf 1564843) (lf 1564843)) (node (lf 6510321693) (lf 127553751547992) (lf 6510321693) (lf 6510321693)) (node (lf 3408153) (lf 8707755023276515573828) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630814725) (lf 3375445) (lf 4630814725) (lf 4630814725)) (node (lf 15772016811) (lf 7084333436405832597532) (lf 15772016811) (lf 15772016811)) (node (lf 1630279) (lf 8265105220901695832128) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 1108015258624950280) (lf 15906676933) (lf 15906676933))) (node (node (lf 114361021612172) (lf 864780749122306076) (lf 114361021612172) (lf 114361021612172)) (node (lf 35737416605737) (lf 7822203200455068467230) (lf 35737416605737) (lf 35737416605737)) (node (lf 8117504253868195217548) (lf 891797947900542990) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654017663150) (lf 9076590800270807924758) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 5973155861) (lf 900814494413422636) (lf 5973155861) (lf 5973155861)) (node (lf 101717107859607) (lf 7896161319033439420456) (lf 101717107859607) (lf 101717107859607)) (node (lf 103366625961301253300994070) (lf 792724804284579878) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310192311) (lf 8781478931584518651940) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 95119098552453) (lf 1008911876090257472) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581245) (lf 7896125293534955274286) (lf 1581245) (lf 1581245)) (node (lf 794719) (lf 81366008102920) (lf 794719) (lf 794719)) (node (lf 3178789) (lf 8707908146763358076998) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4765048839) (lf 3539291) (lf 4765048839) (lf 4765048839)) (node (lf 130303739125925) (lf 7379517370382741323804) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745223) (lf 9371954907919625748556) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040927463) (lf 675621313871790100) (lf 16040927463) (lf 16040927463))) (node (node (lf 46732801187861) (lf 1144003926019784732) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 8264961087021922041886) (lf 3691421747) (lf 3691421747)) (node (lf 6510223437) (lf 936833944576983060) (lf 6510223437) (lf 6510223437)) (node (lf 860241) (lf 1044925280483049504) (lf 860241) (lf 860241))) (node (node (lf 1269899) (lf 900827139535339566) (lf 1269899) (lf 1269899)) (node (lf 35737953558569) (lf 7379517379178834346028) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287348809) (lf 1062946279485440048) (lf 53332287348809) (lf 53332287348809)) (node (lf 15839494332) (lf 7305793455477668479024) (lf 15839494332) (lf 15839494332))) (node (node (lf 100617059377319) (lf 1008918473160097859) (lf 100617059377319) (lf 100617059377319)) (node (lf 8523341871) (lf 7527136372163099492404) (lf 8523341871) (lf 8523341871)) (node (lf 6510321753) (lf 114354578259976) (lf 6510321753) (lf 6510321753)) (lf 3359023))) (node (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 26941189349415) (lf 7822338307344378200092) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107132035269) (lf 101165472088072) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241481) (lf 738671708655091732) (lf 15638241481) (lf 15638241481))) (node (node (lf 5838725143) (lf 900806791725080606) (lf 5838725143) (lf 5838725143)) (node (lf 93091568025198314593222676) (lf 8265096195010743402526) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309215443) (lf 1044920335768289302) (lf 16309215443) (lf 16309215443)) (node (lf 1675403390463148084) (lf 101160975794208) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 86440483642843358226989070) (lf 963869282075697204) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12953526441) (lf 8265060173910305767468) (lf 12953526441) (lf 12953526441)) (node (lf 679963) (lf 1062957274601717828) (lf 679963) (lf 679963)) (node (lf 3219847) (lf 9076843016143592292400) (lf 3219847) (lf 3219847))) (node (node (lf 57727649128487) (lf 1144031966183538774) (lf 57727649128487) (lf 57727649128487)) (node (lf 4362543137) (lf 9371909858729212428340) (lf 4362543137) (lf 4362543137)) (node (lf 843811) (lf 96762929217544) (lf 843811) (lf 843811)) (lf 3506487)))) (node (node (node (node (lf 1597579) (lf 3375433) (lf 1597579) (lf 1597579)) (node (lf 128105521160357) (lf 7822176177757792567324) (lf 128105521160357) (lf 128105521160357)) (node (lf 46734412161093) (lf 7527172407557188288576) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 1071965570347876360) (lf 7047258181) (lf 7047258181))) (node (node (lf 11745222795) (lf 734173611149213724) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959783715651750) (lf 6641602572536254922782) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344237589254090412032012) (lf 936833944040112140) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1067481769849749676) (lf 828744798566613014) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5972877333) (lf 954870334661230632) (lf 5972877333) (lf 5972877333)) (node (lf 65424633258023) (lf 7379562412976084877352) (lf 65424633258023) (lf 65424633258023)) (node (lf 990909030104334484) (lf 135250333057056) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17114783987) (lf 1108013059601661984) (lf 17114783987) (lf 17114783987))) (node (node (lf 303139) (lf 1144021519950659638) (lf 303139) (lf 303139)) (node (lf 1400987) (lf 7379562416274619760686) (lf 1400987) (lf 1400987)) (node (lf 15101305045) (lf 135250333057112) (lf 15101305045) (lf 15101305045)) (node (lf 3375389) (lf 1044942872669519940) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074183301) (lf 3490133) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 7895990175650529263644) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575462789314) (lf 8265060189303468556360) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15369543845) (lf 1107962482066194444) (lf 15369543845) (lf 15369543845))) (node (node (lf 1543675923) (lf 900805692213452828) (lf 1543675923) (lf 1543675923)) (node (lf 11215908654132681343016) (lf 6715425577628246376478) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5436399631) (lf 1062934733740933134) (lf 5436399631) (lf 5436399631)) (node (lf 7449976881) (lf 8781532967083465801750) (lf 7449976881) (lf 7449976881))) (node (node (lf 5973155849) (lf 954857684640227372) (lf 5973155849) (lf 5973155849)) (node (lf 135801968418967) (lf 9371909852132142661672) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164807) (lf 936839992360697894) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443580601) (lf 891802892078989348) (lf 16443580601) (lf 16443580601))) (node (node (lf 6641602578041397330052) (lf 1144021520621748288) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12684992669) (lf 8265096203806836424750) (lf 12684992669) (lf 12684992669)) (node (lf 8523604055) (lf 1044916484389896200) (lf 8523604055) (lf 8523604055)) (node (lf 3309861) (lf 1062977062656868440) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3440993) (lf 11208417415) (lf 11208417415)) (node (lf 103915728511117) (lf 8264961085922410414108) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874309) (lf 90170356359204) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 828743699054985236) (lf 16577847527) (lf 16577847527))) (node (node (lf 117108525670533) (lf 878294296917508126) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388627) (lf 7822284265248361283614) (lf 12282388627) (lf 12282388627)) (node (lf 5436448841) (lf 1071938082556829716) (lf 5436448841) (lf 5436448841)) (node (lf 13577299093589848621104) (lf 828753594659684384) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 85837127663781805736280084) (lf 1008901980485607470) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362543157) (lf 9371765739143089799212) (lf 4362543157) (lf 4362543157)) (node (lf 6510288981) (lf 882806692436803640) (lf 6510288981) (lf 6510288981)) (node (lf 115457101795695841518534718) (lf 8781532981377116962864) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6715398561535624495238) (lf 963886874261880899) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953575583) (lf 9371810779537410097204) (lf 12953575583) (lf 12953575583)) (node (lf 6510288929) (lf 135247849324552) (lf 6510288929) (lf 6510288929)) (lf 3506479))) (node (node (node (lf 10537246859) (lf 3211639) (lf 10537246859) (lf 10537246859)) (node (lf 25841409253391) (lf 7896161312436369653788) (lf 25841409253391) (lf 25841409253391)) (node (lf 127556839325892) (lf 10402594824) (lf 127556839325892) (lf 127556839325892)) (node (lf 1925227) (lf 6494001592850987663380) (lf 1925227) (lf 1925227))) (node (node (lf 47832447049751) (lf 954849988058832926) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702322573461) (lf 9371954882630858309662) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327403610195) (lf 90170355646496) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443662517) (lf 891820483057057824) (lf 16443662517) (lf 16443662517))) (node (node (lf 86441664369572064459407374) (lf 1008913530995081268) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 499755) (lf 9371900847131911159852) (lf 499755) (lf 499755)) (node (lf 1810635) (lf 936857584546742342) (lf 1810635) (lf 1810635)) (node (lf 3449251) (lf 7674728341350577111096) (lf 3449251) (lf 3449251))) (node (node (lf 31339370061861) (lf 6198817663272125448220) (lf 31339370061861) (lf 31339370061861)) (node (lf 869299194305118384) (lf 7822284278442500816950) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925349) (lf 882806686598234120) (lf 1925349) (lf 1925349)) (lf 3473723)))) (node (node (node (node (lf 1089541) (lf 3457357) (lf 1089541) (lf 1089541)) (node (lf 1044936280432255142) (lf 6641602571436743295004) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 117111747322053) (lf 9371846814931498893376) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 127550328864776) (lf 7852564549) (lf 7852564549))) (node (node (lf 96217938911371) (lf 878294296783290396) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959233624260750) (lf 7822194193255813709854) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114897932) (lf 1071941932861472780) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735087) (lf 1062931982679539734) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825393673) (lf 1008913530189774888) (lf 3825393673) (lf 3825393673)) (node (lf 93696104703966975552176150) (lf 9371810772940340330536) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098999269653250196) (lf 882795697320525860) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17114783959) (lf 1108016358136594464) (lf 17114783959) (lf 17114783959))) (node (node (lf 1400995) (lf 918841539252813888) (lf 1400995) (lf 1400995)) (node (lf 4362575917) (lf 8265006131814288850990) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 1108013062084804712) (lf 14832804045) (lf 14832804045)) (node (lf 3490077) (lf 8707908145663846449220) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3424599) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 7084360458003596869660) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1035945575395639430) (lf 8265105225299742343240) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274567) (lf 8781325797102559870990) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161191059) (lf 954848888547205148) (lf 14161191059) (lf 14161191059)) (node (lf 11879702697) (lf 7822230222052832739358) (lf 11879702697) (lf 11879702697)) (node (lf 7449862215) (lf 698140415546802196) (lf 7449862215) (lf 7449862215)) (node (lf 909393) (lf 1062931982679998486) (lf 909393) (lf 909393))) (node (node (lf 10330573028833030733832) (lf 1008900880973979692) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 9076653869361651925142) (lf 8264925065921484406828) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999917328870719638) (lf 1071947981182058534) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16510681272) (lf 7674638259462424887334) (lf 16510681272) (lf 16510681272))) (node (node (lf 8412526040113556504708) (lf 963880282359513160) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592311) (lf 9371954891426951331886) (lf 4362592311) (lf 4362592311)) (node (lf 8523603999) (lf 1044917583901540360) (lf 8523603999) (lf 8523603999)) (node (lf 3309863) (lf 8781713156148537688168) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4899282953) (lf 3309923) (lf 4899282953) (lf 4899282953)) (node (lf 130303739076749) (lf 7822284264148849655836) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 85221546491912) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 81369766297620) (lf 16577781927) (lf 16577781927))) (node (node (lf 954862087519248530) (lf 810734798842003486) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 31339638579237) (lf 7527172388865490616350) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101206733) (lf 738675561106538518) (lf 15101206733) (lf 15101206733)) (node (lf 16443662547) (lf 1071947978161569824) (lf 16443662547) (lf 16443662547))) (node (node (lf 121506572181645) (lf 878301994975412276) (lf 121506572181645) (lf 121506572181645)) (node (lf 101717107974313) (lf 7896071249239915102252) (lf 101717107974313) (lf 101717107974313)) (node (lf 761939) (lf 1044936279022436408) (lf 761939) (lf 761939)) (node (lf 140203706269886) (lf 8781541988576371720240) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 8486322024707295297670) (lf 1008922877850550356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114325175) (lf 9371846808334429126708) (lf 17114325175) (lf 17114325175)) (node (lf 123709958095056) (lf 936838887815544840) (lf 123709958095056) (lf 123709958095056)) (lf 3391797))) (node (node (node (lf 11610988677) (lf 3449251) (lf 11610988677) (lf 11610988677)) (node (lf 91277957943850287122169894) (lf 9371909845535072895004) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 630859) (lf 134150821412872) (lf 630859) (lf 630859)) (node (lf 15906726059) (lf 8560081965106489327636) (lf 15906726059) (lf 15906726059))) (node (node (lf 100615985488007) (lf 1008895937332641822) (lf 100615985488007) (lf 100615985488007)) (node (lf 134702591025301) (lf 6715398561528040243240) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610133) (lf 107756703186971) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007253) (lf 1098986069003108384) (lf 2007253) (lf 2007253))) (node (node (lf 999903581552459918) (lf 864791188510081078) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1007679) (lf 7084360467899201519662) (lf 1007679) (lf 1007679)) (node (lf 1826971) (lf 1071965573368102982) (lf 1826971) (lf 1826971)) (node (lf 3178761) (lf 891813887195267128) (lf 3178761) (lf 3178761))) (node (node (lf 57728185999397) (lf 6715326497336932417564) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115624272048) (lf 7527172402059630149686) (lf 106115624272048) (lf 106115624272048)) (node (lf 1925351) (lf 1071957873766367240) (lf 1925351) (lf 1925351)) (lf 3375425))))))
set_option maxRecDepth 524288 in
private def p28911 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xce48064331833a0cc432f81d883bb06740ee81db06460a0a29cc19d0a71433642a8831910a20c2847c4050c2e423a865c20d10ed431e7ef83f28dbf101c86345118dbe161c06184f28a1f1444287441b880a106a0e6c1990399093633f824ca193195c8554877833a21da863c5250865424e0cc909290ef0cbc43b50c58c824282857c61520f914e632f90ae850b14e4142453b8ca61104807443d881e016429d843c8de3187c28086f08f1322043c450c38b86178a3f8c8890fe20e0a850c19903da4282860c625216142fe30386ac9d970c448514ddf9d96377a28fc19d10ed146e28d85750a3d1dce3b986f0a17b1c9c2a15099a1321512215c40d085542ee2d18162a17317dc3564537881a00d429b420f8512083a84ac40706321e148519095102542de2078625006a11ac29bc4ad08510a1629b8586849b0a14126806b046142d633d86a9209b1c5c308487d808e427a12cc25920991c5632484070f0a14ac409871510a221f2405c19d03b91dce3b9880a887f1c9c21f50b3802a0222858c67b0d2d42be19881dca15b1014013841aa15719ec35650a98f321e9243cc22f0731201e43c8806a14f057407150a5804e1512851c1990c9a0732817c655205d428613881ca9e7309b40514ecb9d963ce284fc4070c92148c219509d8516083a84dc3e50b9605f212bc8670cd1092e12b824b073142667ff8810a12f0bfc070509590a21efa765c1331d95424e13981ca8a8b101430f84fb0835150e2a1857b0a891e8e02d87a2a12313a42a046dd8dba18cc308508f89fa106a3ddc40d0f75012e18c804a8f0b19242958432868721443c2434186820e341a1404b8332012a846c007000604127fec003020d012e320804b039910de20784368877015421d430d8e3e1c840844309861a0e1c18448838b82177a43bc05b1ff921762f9871110ba220c43b508b8ae642261ef875ca10f043472b812d1ddd043609581371cbd0426086800f02114216390902aa107420c72f8eef022a3a6a841d0831cae048c7235083825e045c74b50818176036a83fc3850ebd1f2643887c88f9b20143e6507d8c7e19a283dc225050141e631b81be8a1f143c2c3432d8cf61aaa0bfc38b070a17140bf4327865a0c9c1cc507787b60cea83ac0bb020d41ce40d8885104d41c61eb83fa8353065c014823d03513f6e05d80e09127052c7ed85868bcf0dbc1ff45e58bce15cc2f247fb91260e0c40287faa0df0c7444687ed90fe1fb20b3c14902cd41b61b783f6a0d717142ef44eb89d61b9a834c19f04560072833c3d507ed41960088610a0c70a2c35650618f6a21ce4368872a0bf0e2c1cb8260a0bb067432d8610a0b71ac43bf505980c21ec63d8887991061e023edc8790fb5415e3588860901f018440788810efd20ce43f88328833101420c50559102203a829d05320aa3b740f18ecea0ab07ec0f78ec4a0a73b1c77381e91da941460cb81a8a09f296c0c48a0288af101430b84570831413612683988dbf1b7c2c3504b8c2e116c33450498e161d32823c0bb01b941162e583e50ebd1cbe2e3872f0eb9410e0a283c901da05ca820c145079a02440ba46f98e0e1be4308417d829605f22b0c3d90b861d7432b83af0b361d3c33d80e4893f170c81f44998932158424f503f87b21d7a81ec53120771ddc3d344018b4a1d3a072c74d0e9e1b74316861081bf037c00380e487ff10041c283fe8edf00e4213476d80021dbc3b650398d02121281ac059206940de38b875d0af61b9a3c8c87f0f2140d6207853b0cba10fa819c629084940c6315820b0ce940be0ce832f04220772816c619035140ae1ef875a841f067432a820f03b540a616c8398a04f103c236865308794096168833ca04702ec0854875881a066c01d801c8ee71dcc43a50219972161a80fc637007610a280ec8511015406e44187b0a03311b43dcc653201d1dd605e8398850f1dd43dc406d829e01b2141c28705060e6221cc40f0871403e207843a8f47103c80740d781ae1e8a80bc4c5202b1de43d450138c621a5a808c67b0d51403e330843aa01b197c0ee500b8176041206bc88910a5034e06b80d300394026207843ea00f103c330843e9ff705247fd41df833a19840ef5005875a0ff2801c3af07f93fe60a48ff890d71f0c412c88910491f9e43c886a8efb1df43f35001876a1d3a7ffc883100d3ff633081dc9087214c41dc889107520ae3cc88548ef31de441547c5910a1f1241fc85910851dde3bb883e8fdf210c42c87ee9fdf05247f74ffb8b4e3fe61d681669fef202c42887b69feb16942594ff38fc221fc3cd4fef8b523fba7f8c669100e220c4314fef8776059a7f6c6570d513fae11482969fd3180430386a89fcf17d42fb86a890df1de44374fe5868a0e4c14f4fe3833e06841cc4fe18452099a42dc3bf10b53f7e4008799910a1e627eec1ad076209827edc0c302f91f7e44287de9fb3104420985869faf139c2984fd585a23f4e11483b107313f46063813a9f9f059c0b183b301c1216e167831c8f7718cc21546b191021eea357c6af0bfe1ac23ecc77d0fb11dae3b5885b0be5223e140888f0fab21c43ea47cf91121f3a7e6c0bb00393f2e0a5817e9f9313a428c4fc78ffe3f1644487a28f5721643d548879112221a7e1c3690f3f0ea41fb477b8ef61e7a0b2c14902c93f0634283970b0d) (q (ReplayFast.packedGroup 6 0x46f616391bd233e310a8dfc059201546f6163919f14da020c8b751bba02a131a8dcc3d306ca0fda8dbd1b522f2413a8dac3ab076e413e827818f03062b4a8d9c2cf03861e2c3ea827e8ff71d0438782cf0ff546be1e991aea3630f4c1d791af86ca0fea8d6c3cf07a22ab28d5d18915a646a61d79194a3130f848c4465d8cba10da8d3c74f0d0e126a8d2c5bd01ee10c480b8176a2ff45fc26351a38192055a8d0c4e90a29467e1ec83fca33b170c8c340d981b205928cdc36b07fd4666380874ca32f1bfc3a647fb8ff61d5a8cac2c123270f541fe51918b821782897d12f0929463e8be8496a31b0e8c2c880752317033c0ad5189813a22128c3c5970bc1119e2188466a30b126c8be815aa3070b242f35181813a0a6a8bfd01502ed1f663ec882ca2fb207c3ce483f907e22428bdc635037145e604181668f1f1e643c7517780723b2a3cfc3d306ba1e7a8bac037036d45ce0e78294a2e318ac0dc516f8b3a3fe28b6c59d02cd45ae02c8438853f0f6c191829ea2d3188c888415f8062038c0a4815f0b0d3f360288fcca2cf19340e55165a0b244428b1c0bd05b5458601290592285457e0228060a27344e43df515d85021f543c5515b87ca172c3ae51598b861d728abc055219d438617d80de8a03140487051558c8219a213cc0630392024c07a876c839b1864012864100821e043bf901b0d62212c0d5885921f6073416783a304ee09e48a9c7f10f86090a85fc601217d4546011845d220544b601b912ca29f17247e5514d841606f28a5c3990dc31b8416d50a78062429a8a4c057065e202a180c0370c6a0c040de5147907a14b28a2c035084d450e30c9110a28318dc01d842ca07301a481c46838d0608c289fc021227b0104030513b81760bec07051398686018289bc4870831095e1a18256a26b11a442f51338c5211bc42f47bb80721eea42fc03510bd106e20d84190b22139c898c49b225f207c3fc50938c8e424a896c2170c5644ae17d81bca253191c4284f1b85ca3c6a893c0590f714496243911d8c46106288bc653222d3ef6323802122393c6e31081aa9c5f3ef478d8e2ea12b188c84a512388de19d2342c4830d094486168833ea23f20343c380609e3704cc78d511d84f6446e0309119a0b6072a88bc46d08754456329867484a7094c17c81b6a22719840ed5111805208dc828510f9066211a886c6350379442e2b98540a21318ac0dd51078af6177a882c02f0c46440c171880d050e06aa881c4fd08354406292844b086543fe31190511fee106a87ec5a702c943ee32081f503951b7e02686de90931bd430847138db215143898849101143e61cc825184a2019e33f806690cb212443242d985b213aa87bc22f0c2143d6289842c80cf019c11850f383d62132878c3d707f943be32790aaa1db166c3a450eb8712059a874c3250215439e17f8514a1cb1fdc3cb50e387ca412e2e58fca8dbb19ec36e48639ffe218c82550e18c3e106a86fd0df15c603b460050df81e603bc56450dd84e2072a86dc3ad02c943661ee8178a1af0b4c06250d58bd21062869c57d0bbd43462e2817a8f77144c3dd50c58b960602857cd210b0d3f961ed8fe4a1431dc43df5095891a1062847c6250ce940b602482710c82072a7e7c35117913b2e3178428911301dc00e48858b8a3f2a440c64f202121fe2ce816290f716642f148718af61462436c28b0cb6076a288cfd90a21077610681dc90d305247e74715809a1c5242fc40d21a1216e22790ae90b301048624851808a428236ec40d0db9213e02790948f0b101c3c2484d809e3b2a425c19720590436098810c8ac3158424f41578286055a0b7c14502dd05d60a281748357065c0d54159828605620adc14302b5054e0a1815282ab050c0aa441d880a107241bc34910b505de0a2817682e705140b94171828a05c20e4c199039110ce2038432839706640e547578e821d5a402c45b211d1eb640287ac8f4320143d04795900a1e52410c859106d1ff642c88208f2721643c947878ffa1e1a3b8c8510ee1204e4288812903f21c440f40b990fe02e23f0c87f0fc11fd644287f48ed322143b4481b910a206a3fbc8890fed1fa644487e8909321b443d40019102000233cc8690cf117ce42f85f28ae3213c2b84847909615c23fcc84d0ae11fde42385708feb21242b843838ff20e0a3f9c7f507051e2e3fb83828ed31fcc1c140b98f1602e2000c76900011dc63b88000a177052485d506b8b3a41aa851c04f214521f6228887c8877103c21d5079833641e20d4c61d035141fe2e1907ea073104481c50418b7a41023b7c40d0edd40ce2069032a063195481840c5829a0312118c19f0461076e0ce81da83b306740ec4485882212120b0c14902c1058e0a4816282d305240b441bf833606fa0dec19b037906e60cd81b88377066c0dd41d7833a075a213c40d084d10b6206842c85b7068416d44f3882613ca0dbc19b036d05ee0a5817a8303052c0c04179829605e2214c40d0851109620684248673015c19c443d8cba10f2817c057205d09360cf824c841f014c107472f87be1cba0efc05b03bd407e206901ea1a312a4214509787260e3c19e426b8176425a132c265071209aa21fc40f087d423e016908ea19f196480745378c5e14da7eac3db1fa91f063fe87c086470c8c1cc500d8cae19ec3084339833a) (ReplayFast.packedGroup 6 0x16745e692190dfe30648d3921ba322306a8d3c4df182e11fc26680cd09ce15342c88507106a207c8d3521984fa15bc0c585e52429485e273854d0a0d48560c48c1ca3f316a48fc51fd8b5247f2909c2bf039e086a908c5a9241f0eec3a6520d87c60a7638f85c70eb90a6614e838f0531482e3198738a413139c3fb5207839e0d028d3c59d07763fbc03791a6a40b0f8c3af5203810a3fba900c59b218547f61dd8164a3ef1d9460251ef87763fbc255840085031a8c14051e3903e1ea28e5c59b0e9d223e351888f0ead472632f81d8a37b0a8c1a551ad8d0e45fa8d5c3af0b3647243a6517f875e1d3a758c59d23a93abe02981d698030a9c112868900ea090a5b3c225038609fa5b2c4df0bc92cf61ec83fa96470ac41a54b0f87aa0b041fb4b038c6206ea571c3cd0d4216f423f809122fd2b8604887d985021f642634a6d81561792371c22522a513ce37184f28fe70cbc02b900a8ac31b948b1427d8ac215bc757818b14da09f41d691af232a460c5878b03164a0f240768225054e16748c88b230b72024435087f295bf1f5c140427d9d5e15bc2b0818b14da0ac413e4a6d875a46bc5a78b69079203b42ce916f232246540428b67167a29b45b2427d8ade062c2b083ad235e16a40b3827d180646540429191171e2ffc86f8c01079a29b62dc80910d4211fc268917e84fb0eb40b38a6d02ca031c03791af06a603b41a5827d232a02145d48b81174646441b5810907fe13440558eb086eb0dac1fd427d879208940e1837504f929b6343874e84fb024413e43758fa21f4c3e287ed23f60dd418d4a1580ae075a1a5c3a306951fce56f828086970b3c1a581a505d247dc123478b8c6206e22b0c56f235a3abc3c583ff06ca2b8c1b587f3059e0dbc50a8347030628941d182b1116a22e41d78561232a29b45188741044a2b823c5d1ad05420b241608a15075e46bc8d58ae3068e0dac3f982cf0306289445c88b514620e8c11281c30f161d042b08a6ca35b060c0c58a6aa3570ebc1648a1505820a848d783fb15c60ef41ec8183031603b41a98a6b144a28c4536822503861a7c13f87d30fda0c8438791bc9ff71c843ae4a1583062852571c183149d2b860e1878a8fe7060c520478b879205143f9878b0fda1f548e54adf82ee1f5e3d587d6955b0eb48d74a9d8b2e4642175c2b1034a08fc1c082ea8adf3abc54e856f074e280c1d18abb0b52478c56983af23312a2e0dc88ed8c6a18c43a84821810a3fea2b7c82115ca15bc8f18ad3075e100434686910b4a1d3447888ed1d5e1bfc37a870115c218445458aad15cd2a2e55d91af153a0f6438e83fb0eba0dbc2e38a8b037204240d2855721be3a9a556c8210ec62b92410c56f23c62b4c1d784010b4a1d343438eaf153a23c4476856115ce46ac55691ad044a1a8c8d791910e022b245718abb0b6e1c3c3fd88210286222c50187c51ff601bc8fd456fa3c62b4c1d788f111da2b7c8f7888b0ade2b942b0859b15ce46bc8c88ac915c616dc38791ab10432ab48d686a30ead15be8fe8ae70e824804570858d23c62b4c1d791af15920f2c8f18ad3075e46bc5648eaf153a06442ab8a030b5205948ca874d018e2ab43748701044a2aec167834d05da1f743f287f1104215bc28351fda4022b847578a9d23fa478c56983af07b20fec1a391af06d60dbc5648abb15160b3c0c880cd034a280c17485a9232a1f8c3a78aad0f921a1c8fd51ff8b4247fa900c5a123c62b4c8ffc3af232d47ee11282a7048547be7578a9d0d12478c56983af23de47ec3a651efa3de47ee2cd85a915ca064450151ef9d5e2a748fe91e315a60ebc8fd91ef15c947f603780751fde280a8f7c6e90fbe1f148f18ad31d5e2a748f783470322280c0b280c705fe47f455d51fb8f320ebc8fd8a0300ea16540ad80c901962aec8248ae0a3df0ffc1fd82a107aa47bc12151fb8d123fbc03791faa3fb47b417682a1059e0ff41e98ac8a3f7206c37f8ae10b22179426691f0a3f30eec3a751f78fc21f1a8f6c7c50fbe47b28f1d1e30ece2b928fac4e31bbd47ce0638504a3e311fc24d51ef844a2ab28f6c24307020bb28f3c62d2161478e2cd91d50eca2b9a3b8c8330a0d17ce3b885f29d5f478c75791e715ca064c8e18a02a3cf3abc8f38ae723d7170c8f4c59b0bc1479e3b291e39d5e478c50191e703222b928f3ceaf23ce2b9c8f18a0315a60eac2cd91930e9e2ab48d6869f0d2a2b7c2ca859b0e9a1ba43a081430e0246bc8c886ff15762b245718ae1074a16dc273870f019e1d5c445879910621fd40ad84890a15479e7578ad3233f0eac163919ea3cb0b1c1fe51e39d5e2b4c2d483ab22f147861b183f6a3bf11fc3fb487b89be21ea03cc07f00f200728eec6ff23b110ae317842aa3b70bb43bec77d107147661dc91d78b361d328eac5c30bc1474e3f687a6a3a3196c0ec51cd80a60a6a276c3b72399031627680c4a39f1e8441c51cd8b3a45e28e5c31b02da09f28e0c5bd238147261ec85c307f61ccc3ae51c79fde16a412d874ea38b06b4182519387560ae48c951c381063fba8deca69236f166c8c851b588fe131a869d0d309613abe0c48183031646d48db91bd23860b1c2cd917907fa0ffc8ca83d306de28c48c8874d149e285408490df14d21ccc155870f1d5d470e53585a922f147060488176a36f413c8db859d1839))) (q (q (ReplayFast.packedGroup 6 0x4076317901ca46709f467b523184fa319a917c6bd18f948b63ae86a8a28707ec8a150e78072420280ec4a72161368636887b88cbf197c32d86571a81197e6d2865f1a7d366602384329b1305340a4803701b935f633d905c9adf05340a485790b06037487380da9a9f35146a48cb78c5e32da69ec67b0ebd349e2ff869699ab185c30c8d450076346a65bc4a7085132766a5840f1a8e10346a2857f0af2160c39b87351aa614546aa853d09f6148c4ec4b6d91fe06144d64afb88ba1e043bf8fff20aa429443e8d530e6235523dccc6d1a9604cc67d461b825a331a29dcd47096a352220ec6ff0a3100f60a5827d19f500ae015853b007a35146368039050d00f629d8c8f1a9e00ac01e823d1a3600dc6368287998e04b46a5403d8af2161420a84b30a76323c6a7849300560e2c1cb8267007a00dc66384150af2160c5b68d4a844311746a5403d8af2161420a84b30a76323c6a7802b003e0e2c1cb82671a3631b401e8221050e0bfc3a8422198da346c249861b1a8607f40d48afb0f6e088480e8419088211243dc8d46850f124c0a5861b0292037c27a841d101a0a1c0d481e71a5e1fcc67181211a9514ee3668c7b0d9a00ac9168d6f003e327429d8d27006e335229dc1f922d21edc1a18cb71b3214ec6be80470892018265bc1f922d21edc1a1845f227e018435e8cb7008a368446c82931a7914ee0fc91690f6e40741a1853b227e425465b91171b1148b601c8c7b19ab33540968d9096db145c27e8b6c990707b4326911a92a325446bb84611af1254622684511b0924ce88f8418925f053c0a582930145249e1ca85830a7248a4373492598e200ec63448db865e4232451cc930892110464a86610875228668f84491a4112c646c80ac891f19540ed402b87160e5c133814d029e12c4247819b10ea24d4015801d1142228c11d922e914715e42c284b3072e05241c88c9d1b42236c14b8d3d04e6254403a88a291b7082c35e8d9891430e2c1cb8267091e053c0a6819b003a17ec0df893502920e440a588db114224946888fc3030a24b2492c38b072e099c2bc8585029e053424788750966066c00e802b034612c41c88927052e48da247c4b107160e5c133814d0722053c2479231125e24cc4928297033a0074641922d245f1adc64f522d892648b2641cc9d2466349a492c92f029a053c4928c83246e368469382731a7a067400e860303b607849175237924a053c0a580a3029a053c485819d003a103491b522d881a1adc6b84c83924a053c0a58c9f04ea028c641492f925e48b464e5231891e12c41c5839704ce16140a683910af2053c259840d003a067414b88d9121624944979239193924be11b823b1a4d242e485827504e234fa485c5850afe15e42c18ca704e6408246cc14f0296028a247c4b107160e5c1338585029a0e442bc814f0296353c6478d511a36123c11e84b3081a00740ce82971a5e249413d80a3195112c61c5839704ce16140a68579029e052c4978d4f191e00ac68d823d091e12c4259840d003a067430288d91a5e242c0f0923b0352351c3d7864d009e1ac40e5826d01460244654490b833a34bc30285fd121607a48918d4c891f346c11e814d029e24cc24784931a923514206801d033a17f4697842908de31b410e81e7121500ae6478d4f07160e5c133814d029e066c43a8935003a35140f0840f0926186c0158d47247a10644068c6d0f0e48c291ec44918d948e66468c83191609c411c8924926b05340a78934a237053c0a580a304da446a49ac1bb033617ec00e4933829a053c4998935003948de0a5893511b60244656849319053ce679c81e303f231aa79ccd1903da31a249cc93903f607bc68c49399a4a078c69d492f8d9a0e2c1cb8267246e05342bf8391029e327469e9239003a066c302860b1a4e08dc0f1890b1e7235bc91d8d7d247a24bc21889390d521c7c3ae523d83360e2c1cb82670b0a15e491e8933096211bc10e523d8336087423784d11b1148ee807846b04393ce61c5839704ce34f40cd8d2703c6327411b890b0b0a15e420a916909661ebc49986b1091a362479c8d7d2032087279cc14f029619340278f38a4730e2c1cb8267246e34f464e814f029610342078d6f1afa00ac326804f2476349c11b862303c6414491c87aea47734f42078d7d009e19342068d6f005617ec0a7814b0376078463d844900c21dfc91cc6b11e7343740e58f39196d48de0a6814f033a0074206840f0bf61b3464e8d6f1afa00ac9198d27037607841058c7b1b32117c91ac0470c7e185c12b8060a46748bc0fc8c7aa45f10346b786230056103c6be8c7b089248ba918c04700c148be0239164924f17ec2068927047624d42498d1f0376082c3648d6c924f322c0dd820b0d92326a492c14d029e249c492801ca45b08e4645522b81de05c218bc757062e09fa824c5a1076a4122914c2fd0371489e03a8158a2fb133c2c6807502b245f490e52258fda200a911c58f234548867f7803123f9487e07d8101003948762c691f08df71bec3848610a42b0f742e4810302f9483e2d685b11861469e26283778ef22102123c3dd01fe05e2120c24706ee0902827c5b10b662b722b7c5a30dfe483a13ec56f031209f23b8c771103909f613e856f03164854827859d234e483a90cc59d0bc1469e38086e904fa15bc827818b242a) (ReplayFast.packedGroup 6 0x28a92ac14902962c7450c81851521494e6a48d8d212634da928ccf10242364a925cd5103da34fa922cd4d08a6351a889c45f08ca35aa884d0cb180943ce02d9112a19712e4851c4b71afd322e02d86612196317e80485390a8130162c2857f0af2160c6589021096a32ba59dcb3b1a5e081469d4b3b83da07d46a642a99756307c1548d2f03863012188c2031a6108ee015924518c2014c635805118ca492c87990a3042e31bc1888c5f18da322c63d823b07160e5c133839507220cec04d8b3b055a0fdc5a650a3a1e600ac0018c6d248a3184029924b07160e5c645826724a231ec62f805518e631ac0288c6518d2086c0d487af0d62494c85150f38056000c636924518c2014c925838b072e322c133925118f6317c02a8c7318d60144632910918d206a43d786b121e6428c637925386321cd4640525183c2442479c4c8b98da322c925802b248a318433d864f01361ab2927c0110026193c059524b98da1b4463c52498cb242aa923c4890fed491604580aca48719ec32d8391072a189468a905d0e360cfa918c71f0a7945a669584c11949368e35e8c9e9a13326c11b8d249927368c6494d058caa423a46acd091a0a12d4689489d8292052c46a81831139433e65a82711a7540c668c8271194924e668c8939205a34926d3c4b7194910761cb83910839368e11b8d1e9b4323340c189029907359402384b5096e35c4656867b0c9e1ab41498c831a6536661c585790cea21f410d4d899a5635848968cd89aeb40bc6784d15833a02ca686cd0d1ad611646c24d0d88ba11846b34cfd9aae04dc6b54cdb84fa3402451c6c318f902ce31283950b0619ec30887370e6a1b9a015c02b01652286030905b21251ee637a874c836304b469c402b9b4200ac3dc81b10d82366a43ac2031abd00ae0d887b90056322a408cd3f1a6a0fb62608ca6805702b41c58397005609840d8839107da1104818841d852e23621f6d117029e05341c583970056098443a84b103621ee41c883ed11b20a5c32a820b1022107402380431aca35e46c08ce9214a45244068d590f0e080c923441d8b0615e428a820b0caa10743bf9055114235c46b28d6b0c8a427c36f8d750672339a450c655041610743bf90550f023ffc45190a511423602451c7811ffe36546c492429143429484f8da31b4e191419c86df19e520461058655101605342bf8391072a160c0a587370e624912258c021004e324a20ec061040604640998ced229235721f6d117029e05341c583970056098443a81b10f7234046828027008e0fb440888151ffe1e1c030820319fa1cdc89692431a290fb668991171a0a19140a6814b1b3214840838cdb0a4a3432015c1b100561074867916909ba18943dc83970722052c25882970536195481891170cea249c108924909be228413e923119ee322411b83ed16b122860a4814b1146228411b924b07e249365b08a23030e2a6a925cd0108923412924c38b07220fda8b4c38b0af245a43a652438a0242946685169829e053401586250d2e1824305801d003e107486781b10f720e5c1c89169088211b405688d9052e24d439b922d2462110492392430d8234aa923c061008e04dc6bc5243a4861b0464f52438f02406c0f586c11ae148c69168c911ab2355c68e80470c464592916c1f9040634728b4c02b029e053431286970c12182c00e801f0bfe1074867867503c21cc4056814b222e490413e8d171a0a203c686441d8c4a15e42c184a708de45dc20e8424a29b130480c8c72a19f06c463e86c10f7124d61c583950caa082c8b8893510161c0401b8361060d322e3608c7c90fb1cdc3a641b1805619ec43e81b0924f00940108c8a90fb193c1c5857f072215e4354874d0e621d720f5c1f922d106c601581b1203a36843dc8c9b18f235b401081eb10fa34948b486230f6e0d0c4939165227e011465a892f1a75249e2208449219e35ea43ed2430c6242c40a584dd1a1d1ca63588851196907ae33d81e103da07e41018d3b1a4a357c0ce865b0c6224d4493800b0c2106c60158da10f720e5c1c58261036207ac64d8d8f0e5207840f682031a76357c32d9149024233ba394c67b0c62490c0a7814d10ea00840cd814b10fa1ca423b8d0f84fa343a394c657081e402430887290d5121f66c7867b0afe0e446cf880f1af61964916480f808e203c43e49178a4236620f5c1eb005619ec2bf83910eba193c35441eb871615e4398874c83631ee46d0802b0cf60e2c1cb82610c62490c0a7814d10ea066c1c885790b0631c463c864f203231dc9188917003a184401b81af0362318c28b84fd248e31ac8a6873507f231bc1f681eb1631453663b8c73029215fc2c1914ca48f31dc63981490afe160c405871b229b320429e852317ce032453b491798ee4064327814f029a21d4638863107160e442bc85830016245c635820b101645341b08c6f248e1cc41fc851518fe0fb427d89a4a48f05342bf8391072a160c0a592458a7a041c19f4917801631dc63986310afe160c33981bd122e320429e852312320ad40f589ab06d631ba48bcc7718e215e42c187350e6231bc28a8c7f03d613ec48b5231829648c2921c14f029a21d422090cf248231cc638844518ed4906920844908ba35e2920cd6508a235aa91fc6bd1ae148f62608caca4771af46c95239808232ca91bc6bd1afd)) (q (ReplayFast.packedGroup 6 0x2cc01580030c4a06f411d857f0722160c2a081ff225a493c3ae908f06c20c3c925875500ba01546c881ed0632351c2958c1280bb00ac02e846d015d0c3e1cb839100a60a6c0ec41ff83c2189402680b30056000c0de80130476066c1cb8391072a160c19f81f700a6076414d867b0c221bdc37341f783ee0c4469741f783da07c46a140b3806649aa026c1ff0caa02cc6368c6903ee31bc81781f718de319439b873518fe320463b81e1211e013436a8c74809b1104236846f18e631c40268785005e4262059c1ff0166346c916902f19be048469140b383c207f40fc8d4301660724144c39707220cc48e6853883930e442bf80b30ebe35448178ce3032e19540ce8625072a160c6aa81c90e6e190c3aa8d470a8e354c37384070a561b643108288816719540ce8c9d01650a2642e89ef0cee18420ffcf391a5e346c0f38c6c805b31ec0ff802d05120c3c19c813306290ce669c81e71a450c5667b81e719f10c3e0f0838b0af21d3431282550e0206e2144c28903c20c546c9802d061e34ac0fe81211aea358218ac65510da0a2c009805724860762187c6250caa2c0c12a80030372427440583611b2604dc6b0428983c20a24581800324f90a260f08655051200b41878735062a016c21f851e862b16142bf85790b061bc2187c1e11a0a0a242c2857f0af2160c1878ca50dd6329423684b91bbd0c3e2bf81e10caa3414144802d0b06052c0fe830f081e016c236900924ae150446d8cab0972356a187c02d03fa0a24187902f0c950c3e016830f1af20484674430f83c200b41448d05088207f43258737061e130465e8ca319761d5436c8714861f078432a8289005a0c3c28f880b03b2000c1458b03062a0ce43898cbd0982360a389c02d0caa078418781d90516202c0018b03062a0ce42bf85830a3e0a242c285790e6a1bc632581fd194a1bae26090ae8c9732ac2608d58867334ac6d281fd0e6a358218ac1e1051215fc187865503b20a2c40580031606015c01683910e1a1d84928865503c20c3c40580570a3e1d542bf85830a7e1bac18a83391ab21cdc34d864a8dd7328c2608ce88c97190c19c8d791b02348429386d9032e18844f6885c8673052c29580ed15e900b60f0802d0512195463083390c960c3c28f880b18e6493c93a464b83c20ce439a8c81005a1cdc63f86d90afe40bc63285830a82341422082890dd6016c9278c7318fa1d5438a433983c200b4682828918c215fc2c1864b18ca015c19c909d18fa1bac29e846d097231d2375cc610caa402484e8c7d098231ca325cc6f024631da016cc77005a3194325811718c5192e0168c6518d631dc0f0857f07220e542c187731a3a1cd42a083451902192c18c85270dd626249278c7d0ec21a7460946eb8e6a320463b801f007231c43788712805b31ac0f0802d0dd634743b9c03716051bae63b814d02961cd48968c8118d2192c375830f0ee631c46b786f1005e000c08385210e271cdc3898c7e8ee705340a4803906c2036a375c57f0b06052c805810900b214f2016c1e1071615e401686eb10fa3472375c03b160500b66318c7718e200b439b812f18dd00b63788c7718c613f40168c7f0c3e151440488730ee61cd464086d90dd51dce0f0838b072a3474183825522e11bc663b81e10882111488a8c7283ff31ec0f0814d029607fc64481a30c622c0c12a80372452000c00f81b905ba1dcc43b892518f231dc6318c7f0c2e116c881880910e6045c3788c650db23204199810490ef21dc645812d19a5322e0fa812d198921de6c781f51a711dce63d8c890c62078412a81b905ba07fc9148b03007600dc00188770a72322c9388cef19ce32fc6768cf519e6185c8a884fd0db21dca938c12102263342645cc7718c6045c6324c8983fe49cc64481e118ee21dc632811d18cd32260f081ff24e621dc6448c8b0242363a43bc14d0afe160c0a5805706720cbc43b853d021d322e1008d2324e607fc6459233025a330a919c40d1a4606740a6814f0072007402b812119bd322e1008d2308ca49cc0f0857f0b06322c0a58477246507fe93f81ff24e249e20ffcc6f03fe31e293fc1e1160600dc93f8c6f18c604bc63b527fa4fe363c09b8d5ea4ff081c664812d1ab949f612a89349a3b34746348c6b03ca31ba93bc4b718c149ce93b927318f149be9378d60a4f7196c14590aa991333bc1008cde990f322408c8c869a63196c8554d1d9a3a07f40f88d189a3b34c40f38d1ca4f3357c1008d1ca4e3081c9385277a4ee34ec0f38d24a4ef07d41008d18a4eb130463e527398d607a463441ff83fe081c634527198f207f4692526f898232aa936c651216949ae318825f0375499e9349266a197301486584c11b1949a69348185031a2332934c8b3030e26c2933c14902964996475889b0326240a4c4c14d029e26244c5801ca4c7328c67484c119e144563129114a4c30e2c2bc86970c5a1d3292fc14d029e1824305801ca4bb195c3564b0384aa2c0a6c8cd39022e3312688c26d24b931ee6c88c7b0266344292ec6b10395496e010913f00c603d607a877e842b18ac10a8674a4af05340a7819d00b6007282cc623005e317e82c905085130a2492b45ed83ce01820e4d02f0caa15fc2c1805b18bd03d60cc87890d62072c0e480930bda03d400052598b7e05d246cc05511b1495e0a7814b00a6) (ReplayFast.packedGroup 6 0x1742079257009600cc22b8c7b0a561e047ff901b085614044028647005a31ec6918d95109618b411990b08c8f48ec6a5452b80b60184020812d024a48e4497851f0d7a33ea28fc5850afe15e42c19021014e363222bc6d308ae012c01a84cd029633ec23d827c88af012c295864700ba103c92b802d08ae147c030445798f61e047ff86d308ad147e022851e8c8f017420792570a56012c0168c7b029a05240a780890466097c10e864710961edc1a18061007e011400e889d19f1191e63d814f0292022412f86d31a3514ae0258c7b0da614ea173cd1f199618c4059825f037e0bec10f405d809631ec0a5805d0c960b9c00f8027004a008c2958647099a19dc25686f08cef05240a7808904be347c23c85368c8f00b463d8149029e1b74323808904be347c661862f085a144c69192331a5a24e482b885a85cf1b4c173806f005a31ec0a4814f0e26011c03087811ffe406c21580890ed608cc12f884b0cee191a215c48708561b723b5c02d008e01843bf86b10f02406c7ff8c7b0cf601bc0a485790b06053c044823304be212c33b89391a3e067432d840d0c5e10b491986f90a311c4e0168c7b0292053c6bb84ab014e0224657823304be010469080610f62212a378c47519b50b9e63d867b00fe02040198031006a01bc016814b05ce1e040308047008a010c6668d3519d204ac46d8d5885cf00b463d901b0de2332c68f861903561a5c173862d1ae51bc67ff8677199a20146bc46778c2e10140168141008e18fc030877f20aa10cc37887430e8a315c0cb876a8c9700b463d8149029e351c023853b00c21e041a18fff2036219c32584570112335483e4457890e12ac2568d4908ae3512325c02d18f608cc12f884b1a3514ee0a4814f0a750176025805d0cee48dc037802d18f605040a4814f008e18fc03087810efe3ffc80d905508661af462e87130de235c432584ad10961c5611980888de316d430b86d30de21062389cc5d0b6a01bc0a08035006635c46958617223a1b4c378c47f0835191e36e8149029e191c04480a70dd7097c6ef46dd895612b46b3467798f6007c01380250d7a192a295c585029215fc2bc8583029e42bc2958d648c9705240a78d710a5634aa323c149029e32b42958ca480bb0174025453b803e14ea02ecd471aa2130402e8ca88a77009c0128d451a3614ae256820384be022202ec0a70a7501360228003003e446a025c02b015a014c025804d062234ba026c02d005602b4029804b18f6017402682030a5600846d18c8e8a5700ac01f802d00c21dfc35890fb0d420aa6015805124a1080e015803f1a9a326c69d8d9b00422282025c05d18f6012c026c2a9040601346bd404b815a31ec33d802b00a2014c02e803f005a14ac3238c951a6a33a401080610efe1ac487d804b04da49746c14647805a00ac01f805d015a014c0288c7b0cf614ac32386d1191d191e63d867b005a0084030877f0d6241543238ce121f609b492e8cf5101e33b2323c63f18f619ec3c286df0c8e43ec136925d1b2d191e3688d2e8a5735ec64d8d3b19de0084326884f00c2367c3bf8d1124b9147e3698d2e887f03942bf83910eb901362318d770882117c0268d648857185c20c43398c9a214218ccda71bbd0c5636e8d9c8553417c92282031af6118c22f8d771aca407491b420388a611446c7405d80560154057802b00b6017410e839100aa0e5c14a803f000600b463d9249061e080c69d8d191a5e32341548d32861f11a465b4203805600fc1018d511b3634ac64f8d710553117c8b04203924e417c015803f03ee1efc1a18061040609ec57c82a91926117c68442a99a9a117c6a241f78c8e424c0e5827b195101761c8802b00aa0e5c02d829500b200fc0168c7b00ba492418781f71aa235146978ca91a9a323c22f8fbc83ef00b415481f719721af465a41f783ee1dfc358831110b244a46cd43119a761af469f430f88d20132154cc7b0882013488982979ada11746c74203996a117c656405d80560174101829708c611946c242979b0e11846c7420380aa016402d803f005a080c64d8cef196a34ec867925a840700b401f805b00b2015436980f5996233ac64b8d3703ee0084031827101e907de89f8c8680bb35343678d48809b129c80f402d98f600b40f0804d03ee080c31880b30056000c02e81bd05f62cec02b8297040a334c0898cee852f01340fb8b3b03c2080c059802b0c62000c02e81bd05f6015c663811319c5080e1018d4d0402346a101c20503f234920fbc04d03c208ec6368c79016607ec634405d80ba081c1028d4280bb21d46a6404d83c21894026819b016600ac009805d0ca242d40f0804d016608ec14b81f71aa2080c6b041f783c20134059823b052e00ac0fb805b061e014c26082a8861f351c1018d58855332ac1018ca8852f1cd402ec297009a0784059802b000618940de823b00ba355410181ed1ac63504927865506c20c3a14bc1e1009a02cc11d802b00ae016402881f7249e492c14b84c11a8e07b469a4297995207b465341ff86c2042202ec1e1009a02cc11d802b00ba338c10181ed19ca3384927805b00a6498a02ec05d072a0e4432a83450afe193c3b0804d03c21894059802b000606f411d865503ee0bf4896864f24960e5c1c882970ca615e42c1866b06d6146421592410eaa0aa202ec04d03c2)))) (q (q (q (ReplayFast.packedGroup 6 0x11ca154c01320c90736327867b0c1a183c0e642978cf60e2c2bc843e816f31ec02180b7051300ac00886250c9e004c33d8611072a160c14486f50dcd0a2600886250c9e004c85a40b7808e00b4030877f0d621e040158407007a010c2c2857f0af2160c14b828900ae0aa42f485ef0c8a327c8108cf122ca018c3b680b7023e3622154c04700c21dfc82a8433055233c42928d9285531304651852519650a5e02380610efe4154358802b00a6014414b84330552424c67085251a710a5e322864d1a7d0a2621788111216459a026cd13212633e201ecc7b009a00f2110c4191fee4142026c2891a9231ec00f804d1a8e08840218625005a352c239840d052e00ac6478011004212d44078d5124da355214bcc7b003e01346a38221008e010c0168149029e14ec25680890466097c68d8061101e1e046aa901b20a218843988d52851331ec00f804d1a8e0884021802d050e35146a580271a8e011c57d8060807b007c0268d47044200f2143c46f196d08862208449089a353a026cd4b009a0164143404d881e007c92b8d2f008a010c0168c7b029a053c015801d216e3514110864700990a1e0908ce28393121c38a404d9a9635240cd838b0afe0e442bc804d04360fdc67d85df0baa4952026cd4b1ade186a00fc003005600d40268d450442000c0158031009a331c0198d1b006a3514021802d18f6007c0e48d43220a352a00fc04d000600ac01a8d450066346c3118031198e007c0168d2f008a01843c08fff22a2352a108c653050d0726108853903910136001802b0062010c1cb8391009a0a2432a829705ce0a6c0ed8211061e49bc0958310862b48f46b84311800600ac0188cd909823282187cccd02563562173c003005600d4026829705ce052c053847304fa2352173c003005600d4920429780860a2432a828718f50a2614b804d18f6010c14480031a6a34fc20e83ec852f0134001802b006a010c0168c7b038201149208289083a242c14b877f0d62424c0e5864d1afd0a5e00f80608513193c143c67b0012002c0e6c38b0af210fc35441b1808a0704030877f0d62424c8519252809b000c015804318f601340e0804b008a194c0198031006a007c63d802d1a1a10ac0d88cc300c241643c0877f04663ffc358911d2126121c8608cd8836300d468680450066007c0168c7b00c21e043bf8fff0d62424c0d891510832348c6c9848720b208cc86041b1806600b463d85e90c46072c695826d0012002c1c585790cf610fc355404d808601340d8805d025a04ac6ae405d8b06000c329800b18f615fc02e41b18086000c015804d18f600c4329800b0afe160c668813719920176108902f1a2a0a242a09006809b000c015803103623312025c653000600ac019814d0afe160c0a5846d204e423c10d873506ce04142a0404398f6012c02184410a6e444c021804b18f6110429b82968087012c016805d1a9a07346b68027008634ec1738d7b050e19340228061009a1ca43bf428780ba010c69d8045009635340e68d6d004e00b463d828700c234943c086310166097c0df8fff043e0bec17e8cd30a023672173c05d008634ec022804b1a9a07346b68027005a31ec0a4814f05ce000c02a8287196a018469287810efe097c7ff86b10112437424390d485cf103c02e804b029a053c1738d25033600cc00e42e78096010c02e8d3b1a9a00b402281cd1ada009c03087811ffe188c143803105ce334a021c05d009635340a58311081e495c0188cd302560c3c6af804311b633ba187c05d009635340e68d6d0622103c92b80331a4a188c018830f19a50c460e68c7b0292053c0a58d7b0622349412f8033011212ac23a8d0e8623011c0e68d6d050e00c46698623008e0c3e013802d00c21e047ff82e7a206363a143c1cd1ada188c013802d0292053c03090590f0208cc7ff9137011107360168c7b029a05240a7840d006a12b429b80890466097c6928025039a34ec0ce9257003a35ec01f805300ae018465a8cef0f021dfc80d905520a213043c286211b36367c32f8314839b009402280610f021dfc80d86b120a217a442881cb196a09b405388d908f101760258c7b0292053c02e840f08ae073400f8027004a008c92b86dd05ce022418886ea839b115c02e804b18f60a1c0e6830f0a3e103c92b8035006210ae665812d1ad50c3e025805d050e103c1879257006a48fc6a2430f8096017422b8287005a31ec18783111b1a1af46a4430f9a8a34cc2958045061e0182188c62f22690c3e6a2890b0621073663d86dd00de00b40a08149029e000c01f805b00aa0224325825f061e347c0308c591a660734656428788ae0174025802d18f60e5c0a48391029e10ac1438003007e015414a864b09564924044823304be018482c8d1b20620c42325cd490c9634da143c42b08ae01740258c7b050e147e33b8d37008a147a33bc3970722492405382948a3f190428f464b996244e442c451f805a31ec1cb83912492446c14a42878856115c02e840f009600b428f8d2f1a9201143238031050d191e63d84ab005a05340a4814f003a02240cd823320b2346a28fc52b1216147c020806106231dfc35890fb062114ae045851f8d7a147a215c04b00ba103c92b80330062016c22b802d18f610ac6638cc3199e1af42558cd90cf624bc650804120b208cc930442b805a) (ReplayFast.packedGroup 6 0x318401f8c750056012c6398653009a0a5425c90ab18f9013600f8c77007e31d4015823b18f6012c63990b718e21154207802d24ae0aa40188c6918c6441402e8c6e8097007c01f8c75008649da015c01f005500fe00f802b18f6010c1cb839100960a6c14a803f003e08ec2558c77005a16140a6857f0b060aa48999019218231a46388c73046600bc22290ff09ea13ec27e8c7f18c61c040af404b807e010c00f8c7b0096013432a90ab18c2453463e404d803e31b463c922f009634c463d404b807e007c0218c6118ee31b40168c7b18d609c4024804b18e6459c3df8813009a31e422784c1213e31f48648c80809b007c63d803f008631840258c73098243bc63e404b847631b433b8c7d0d7a31e4236840f029a053c3128653009600740cd8d98807f007c11d8c7b0956010c63b8c6d005a0e5c0a48391029e004c001803f011208cc12f8c69009a110429b8c71088a116c0118c7318f21ebc92b86b118d60a5484981b118f9013600f823b18f6000c633814f09560524044825f0026010c6308c6d005a0e5c1c8814b04fa01340318c7324ae0164236829518ca08740b68a8480c7007c0218c6118ee00b41cb857f0722160c0a5842f00c60a5402b81d118ca14fc292816d151d018e63d801f18da010c630804d007e31dc016806300ae31ac260916718fa1efc33d881324ba427c6404063885e31dc2bf85830296319429f852502da2ac2026c26d04ea09c463e8d3118d5010e00f823b014e007c021805518e631dc0288c650a4a014c635864d0afe160c29f803f005a15e463a844b2202213c40a881319021f04433884d18de1ccc2ee8c7f0ba6216c59a8c3f0ce631e2021c01f18ee08ec63d857f0af2052c0538c7518ce177c2ea804d18e2115413e847308f6103c0a58c770baa05340a4814f008631b410888a2809b05340a4814f0296103401a8043803a23240c188fe807b188c0178220805731e400f86d118d9008e017862320a1007e63d801f004600ac0219241050e2542015c03d0056015405780430046007c01e802b00b231ec1438653088215fc2c1804d0e6a150421b404d809a117467e404d99da047c6ae403d8046110463d8537008600f488b8d0c807b31ec207801f24ae010c1cb8391052a06c401184410086449c011844118f614dc01e806308ba0132031cd010232339a026c6c11b25008e01e801f18f6010c0168397029a05241c8814f0296013414380b70046103c92b846d222e0a5413e92491216252c00e803f00b2018c25580890466097c188406387220e5c14a890b1292253403087810efe1ac43c486c10b0a15fc2bc8583193e34fc810827919e1008e63d8043003e013405b8287004600f40168d65016600ac0098011007e01843bf86b100c6014c69a90931afe19ec32782970d51018e2bf80230af216142c18c7b0086007c02682871aca02cc64a803d016e00b4015803f00c21e0480d81eb215e1dfc3c486b1080a0e5c1c88caf0512018c6bf829b03ee09d469a80930416015c4868ce901d21db2059c02d18f605240a784ab014e0224657825f008202cc690404d807a008c02686d51aed02ce01280610f023ffc0a4814f20b2072488e404d809a007c021802d18f6103c92b90b7016605040e680f51a0204cc6b540f5881e495c0a7814d003a066c07a8149004e01843c08fff223617a420c8487011208cc82c84d11bbd03d607a8d32839b011467c81331a710506207801f24ae05040228041194d05061c8840f003e495c1cb8295007a053c0a680b3003a066c92f804d008631ec85b8653005a1ab40a040f58292053c68c80f503924162059c04d008631ec85b840f003e495c01e802d072e05241c8814f007e016402a82950362242c0a080b304be085c0448487039a009c03087810efe3ffc358841924a617a40e58ca7097234fa0e6cce7023e355a0d8c653215505060a086c31ace494c0139138828305240a78d2b1ae2009482c806104661e040448fff224903d668c8d33004a447c88e404d805a007c01e80230056013401f80131aee495c02c805501e9013636a803c8047010c0268021004605044938c85225a326409b8c908283013401281411a4604cc67b414198f6010c00f804d016e009c2178149029e052c12f8089095a06c468040b7804a009c0a4814f050e12c468f84ab04050136023801f008600b463d8149029e02dc0e6804d050e12ac05380890466097c8b49059062901360e680b7085e00f400f8043005a01348658c7b05520674037814d029e014c00e840d0526011c01680610efe41543c08fff0282363462d8d671bbe191488e8623086611fc25f841a8553082c0594293829e05340ce801d081a10bc0a584b51a2606c6239827c809b011c0d8841d00a201843bf86b1009a494c25a811919e106c62178c05221206c469b41cd8086193c63d867b016e011c217803d003e1894016839702920e440a781cd055201843c0877f0f063ffc35887db0d5a09b48b38293052a417415b8089126a121c25582e7223a0c62173c40d18f6189433d864f055210bc17342b7881a011c0168c7b016e01843c187db007a08cc12f82b707ce02c418783119a02416467b430f8292052c13e84e124cd0b9e6418d66852709b463d801f007a00b4053829319f20b9c11983f1056d0b9e0a58cf904fa05240a78089095a)) (q (ReplayFast.packedGroup 6 0x48840704067a3f248441dd814907ae41c47f791fd07fa0d8c02682bd0586019a170c7c50ed20b8411f47b987721ee265dc3490a7532e61dc8398906f0d2441b4c59874a3164631470387ca052c7f187030e9d32de8548310996b0d3418e47038d1e1c0a659c3ab235d32c61d281430fba1f943f8877b0ac60c42657cff3062132b61d280c918c20c42655c3d920d932a606382e8994f0f2c49c870f01e641ba652c6050c161aa249cc5b71271328e58e8ca18eca2ce264fc0cd14f132763868c649937037c72b40f5877203d264cc765173d325e2d0919698d70e041668c6a992b1a743508bbe98b3033c62c4c9387560ff263ac40718e932461df83c51829323e1b3833c991b02dc643c5a5190d322e37f873c99130ebc3a64c878d221bf43a448498b4a10043a6868d0d222122642caf70eca2b6a641c3d323c1320637f874898ff1d945f8410387ba040a63ecb9f18f71d945df46798eca313a10ed1fb0cf2087263ac04f21420a5a638c673043d228e451879a98df0d2460a42918eca2a02035c29100d51fee1e3869f0b6e1fea635c33d038209fa3c9c7930fc931a60e98294866b0cd414a4c6785ae0e62632c6e90e7920de41b922507e5318e1d28593019e055a22bc3c908ad31863cd87e105d1317607b85b9063a474c0b94c5b8fc21e9a62ccff305d9098e13382630066443262bc03300620c0a341c3b50d060fea379c76518291bbe1da83748bd71bcc2f586ee987f0e7c11f447b8d4a11ea602c00301b92cf61da860f0ea12cee183803706092bee307874a95f316fc1e8817295bf0ed438585a10ea12ac61e89258950b1a744fa49898f4221121adc35b17f60d4c58e4479886a11e24a8c3bf07e5252e07980ed15e525268e9831a92731c3c3ab493589d2167c20f851481ff03fc07c801c925f0a6c14a865b1015249e2d28728924b374c6e281e91b8520462d2874c8d072044908406b80d61a0a486c5a9029247e4381867b2089242e2d284010d1a1c0a46dc1c31ced2366278858691ab1e9c451c791027522861ef8ffa913b0164085446d85a211b2447c701242121f6112884a90ef031c8fe4875860a0e640d18223047d07362dc854d0399183e18286310c1d21662dd888e82731e9c3c8813880cf019c1cc48518ffa126a0e3c679048507160e381c50be5213e2e4818085030f3c14041038b92040c0c0484d878e0f3c60a484b8d42175240ac79d0f9209020f9c1f31b923b5c0fa8ef09027039c09d481185fe47f23c7c80f14c504fe3c7813e900b164c402480f819630aa404c59307422016065815685eb0e4c17a82628e07456c82285cb0cae1c0a3edc42d228200d413047c18016006c06e46f787621c24349874a89df00340eb42d589de1c6437b82d4839b139c0e6433b85a20cea0fecfc50ed507c60be80511f9507960f281fd03e23b120f2cdc503ca370a0f9c7c103e607c46e947c19dba081c6e247bf8fd21e5a3d8d1d123921d6a3c6cf671ec61acc7b24789818e0c2a3c2c7e90f1917761f185dc8f071c848ad47738a9a3f5a3b6c0ed06391dae2df90428ec3000c0eb41dfa392077c0eb80570a851cb62bf875c86b70d6c1a88b148e57039c0b94729876a466238dc3a1073e28a22eec6a70d4a177238ac72121161d32389c309060e18c41c68d3d0d2d1c0e7ec80e48de30e3c134465d8cba0fca375c1cf06791b8620b84988dbb06842ef46d5845a0e620d9c3b103661c0c18246c387ca022c82540a1829a0b4c7e9409f8142027a33cc7c90f3919de06880d50039197e2de90428cbb1ffc7e290408c9717d485c464787260e24182409f813e0072322c17d1126042a30dcc1101de2b3a16ac2d50dcd183e1828307006e06ea2f7c2d50dee40da2efc2d300390d3e4c8834f123d17761d88fd31fc60b5430845d5a0820f3456f44758e5a11d22d3cfe321ee0e622c2c3c3077e2b3a2c1c3c1077e2e4a29fc2d5073114ee7e383f28a5700d4216451f870209fa280c06b046112fe8ad925d208912e634c84b18b960f943b0447b8d4e184223ac72b0c21082e2d1820a88df1ffc1f9446d87ba0e6206cc3b301b1115e07b85b902e510fe308842b03aa0cf2219c2d1061d0bce179826888571c6c3928610883b126c3fe87ca88370ecc0b24419879246921fbc1f922c90fb61d3917c872b0f5c8f241b18b5a06c2190c4cf24390c7e0c89222863316e491543158772471a188c3a523450c3e1d891c485ef18a489142e7805242520a3c0c121d1012602490dc8173051c05c42b78e8a19e2154c3a7043905761da815c852f013c8b34293875e2cf2144c45d214909e61db917881b3168c06c42538426094a13ac1ef2059097e1eb8884812718c4049404d85ee0132021c633008508ee1d791ca807700ec83c422187b240fc806875c843b165491342178b2a431c91342118b8a1782105c16502ce01940694203839e41da0fbc5c3211107ae390833e839b40f40b941c98b7203bc0b941b18a923f5a0b6c3db22e5057e23f85910ae10576380874a8283169c0b340f58d2a1002074c5bd0eba1d641de8699237605d205bc71d209902ce1f290c4812700cc12f81be81130c841bd831e80c716d427391a70a5d0176018815d2166429a026c0bd0dc1012e02290fa808700e487a403f8cf61964354402b8d521c7c32e401f98f60e5c1c8801f0086) (ReplayFast.packedGroup 6 0x19bc312862900ba2f7461d86710c56184c3988cf71c4a3784172802f0d9a06ac6f787b30f6a1f9c43985eb0dda105c2f8868b047a02ac6d54cf78ca21cd42fb866f0c4a18a402e8bdd187619c431586130e6211240138cf71e6e3eb436682e51e363d643d987b50fce21cc2f586ed082e17c4345823d015638f267bc43d00561ad408f8ec098773e147bc8dfb0d6a11247c3802b1efd2f76338805d0c521894315866f0bee184c39a87310ca22f7461d8cf7088a36046ca8d7b1b1a00ac6c34d959b0a1ad40158de49b03386435a802b1c6135ee01784fb05ca35ec78d4cf78ca21cc439a86130bee19bc315862900ba19c43128bdd187637dc6ed8e0d0d9a1b2c1728de91c0633dc3da88730ab217aa67bc1a9015636a261dc45108ba04dc35a8f7500563df25eecbdd08ba04dc7bd4bdd9bfa38b46f18e0909f60b9401785eb20c206aa5b4c4311c212c967648ed703ce372258bcf7f1eea11746fc467180ba360431486250c5619bc39a873123f205746408ceb190e1d242cd8671056a2c5c592876716d20d546ca4b6994922f8c03a84d7082e1a2471d8f9501563d52592cb250ece2fa2592c355034a3cb43448767188d2c5e58b876716e92c5e58b876716dd2c5e58b83550ece2d2258bc41709ae138c7bb46718ce22d145ae8b6116b6155420b8f9d1ef20b947994671856219c45e88c2b1842297c0d286891e7a175c40a46718ce21a245e78c25034a136c8fa46718ce2105c5e78c25034a155479e46719f323cd42aa8cf680bb360433886250c5619bc3988b25162e47e40ae8c8119d61d2c6438a5b179a30645ac8c17019e069403a86891ce6017471c4b258ce21894337873116d21d242cd876716492da639887350cde18ac312862917ba1d9c1aa8c8119d61d242cd8c3b16d236560d28d9497bb1d9c0ae90ed17b936567988f2909f63caa6c9c59923a936462cb85149b1b37f435a8dfe9b1337a42228dea9b0f37dc2228df89b0b376c2228ddc9b0716042bb85149a870ea46a183f8980b003c6024d818e6218946b94d7f8b2e46826bac5971ae935ee83085ea9af305546bbc82b0bb535d628a857b0bc135ce1d7874a9ae3162c2d692171adf43342ed4d6d862242a40e44c8d990232348ad4d6b87c61d6a6b3c653086d1a163468684909702444254d65874a055a6b1c3d102ed35266a4845f08a63d3a295c1890a5533ae1dc8cea9a230f246884d61875a41c21cbc59704210e561d58394863f0e9418f401f872e007c343838b04cd357e1d191ec85d70e8c1754217874e085a6aec1fb03c63d226adc18b0322226a6acc18b032227da590c55b0aae2c826abc18b11d535560c889fe9a4b16c42d98a929a47348c6924d538a9e15544ec4d5185522d326a7c5b10b6616b457a452b87860722256c4ad0a5535267a984491eb534e669b8e051a72387a6a3cdf11bd2111c6f54d45876a1d426a1c38d070a0c126a0c5a90ea134fe1d490669a7b371c77381f51da911b60a5846c9a6f34dc7cb84491f4d34ee69b8e051a73111c7084d3788a6117c7c54d358b1a162c6104d338aae29ea698c5570aa230a2697c557185934b62c7858d0b1629ba36ec3cd17290bd61d882f48cef0ecc36e8307060a066c33b4d2b88ae269a040c081003934964738187115d348e0c68193112d34860c581950322280268fc62f084914ae317852a9a3b035c0b9433b867634740f482011bcd34766f081f51e450cee79d8e1f03ce3d2a028c05100a60cea68dcfc52085177e7f185df0731050604281409a3316b42964d158b4609e2689cc632152115a0b7c3cd028a05ba688c5b901ee05da485c3e5121532062d08c80902b01d434488150551343e1e283c315ed087603a8689043934161518d049a1b48448f391f89a1318b434b4ccf8f8a08fa4a4c3cb05620e8c3a08cce8a3f060c3b587a90faa1a7c15581c30a3e25225b3c2b10d3e2d9a682c22504fd34060d282b11cd500b62bc91ad005933f60c18aa282730b3c0c180c918b625240f3813898c3033c6308c6298b70b3c1d2818301921dac62d82e892930f440c180ed1291092e1258cbc99f72bdc0c18a8099f31ba43a6494992921daa0b7cfc50fd21fc40b78277063533de0d28bd492971894316873a8c37252c30d476d87921db267ac367039e425c0b6490d87ca05241dd8fe312191b961f28783053a042a19bc3370dc920de1df88368497456c1d6907107ca172c0be833303e2438c82281490dca0e64035824b02c20a748114c9387b2324a679c5730e9933c60658be899df068400c8011020e0d12676c2db073133ae34986fd0e9533a68bd878b0e91242e0a58fe3121532363468c8c8dcb03043724ce797d215345f646e58dca0b6a672c2cf18bb0f2462e4ce3874a164c8c54ce1828605145054cdf8b42145266dcb89034a2c123fdc2250ff533663748748862b0c5465e430182d20c041304939879624e262cc6e918b1327e0648c9e99ab17248484cd3a2f61e2c3a54139879616fc076813902e533461d791b8999f1a7c11291b2999b0b3c62c4ccb873a0bb2663ccc7185533266f78df1089e37aa663c0cd05d909be137831a998b033490b4c6b8eae1c34635476d8f4e1fb43b64cc387920f4460a4cbf844a0e8c3b44cbd875a43c23b6c2cf069a1db2101c36704050d8e3ef82ec85870d3417642bda3fa))) (q (q (ReplayFast.packedGroup 6 0x29c12f836f042a09f430185fb081e004c005891306d606f48298d47229214e427f854313810eae10a836f06d6244c8b788b90bf6006c005896701b606f40648d0112620eac130838f20050fc61eb914e87df100c07143298b8a486211cc61d047108666ad8da0842b110430185fb081e103410c8555042a19d210dcf5108923d6210ad183081e1034354861f043211049208329042a1d9c44a83f107de086c47e84550b96153c7ec44558036004c08788eb01ee115210dc6090c0617ec00587212056422c27186ad0e5203d415f81cf037e086a354c61f06de1aa444ac767112923f63b389808d53103c20682190aaa0dbc39b87350c3e456c90886a8902303b407988fc88ab115410c840f081a3ae42248eb48d5311546908d988c3f103420782190aaa085430f86a90e6e0dbc1b3836d136226444bb876513ea0fbc201921113d6277c408873522b5204646689030fce344a354c4550432103c2068f7f08923de230fc455043204c46cc445584321034207845108aa04dc58b4455881a103c10c8555088217ec3018675042a0dbc22a85590806277a2aacd3708a2119422e8f8c888711142278e0688071bfc4db43298652110a10cc5550886110410a840d081e17ec3018d3b1c3e19d420187371bf61bfc380821909c617ec00d800b01ea06fc6f080e11b6a0b8c3b1876712f620444b245e789563fba10cc4030bf61554206840f1a76387c38086ff0e6e37ec10c82150036002c4ef8977082e274407a81bf1bc20b8c6da920301c515562018219042a103c30486030822104c2228bdd0c3e1bfc2d285e70b0e171c49686a90aaa2a1470b461f888227341944403842a100c290861f136e179a4e6c21509c526de206841319bd22563b189b68c3f103c5b484028a9f16942714403842a103420784410c0617ec2a78d3b1c3e19d420189eb0c3e1d9c4d58811875e0b24655461f93de182430189d88807180c2a7840f1c4a384410c860908262044713853d0b8e1aa471186d90c92187c201869d112a1a6c42e4811842a153c22189cd0c06182438f881113b227d2408c76707e20ebc40849cd8882138a496c9df0ec627922a7c40f0432111470c840d0826337c10c84fb042a156c4ef4219881a103c22086030bf63804702844f1c0e19d410c854f059237a22f3cd5313d6152c4ef454f854211042fd8603081a38142078e01089e381c33a85e70433103410c8de90882381419482150a9e26c4159894101ea138a2a7c40d1c0a11562a7876707e326ac3b189b707df171c6cb4219881a372c2068e05081e180c2208e01089e381c2fd8675043237dc10a83ef0bae26c210ac40d081e110430486030bf6115419489cd088a113c2288e071b9619d463b84df07e237a410c8215058a02ac6fb8d850d2e36a41f78e09047a24b21f8c45518ee27342228451081a180c6e5860907e21b042188e0b13561aa42e08d9698ef11544e6844508a210342278e07088217ec30191830ce931ce22d8e1297bb103c206924118e5273620789cd081a11541948dcd088217ec3018e0108b6384c33a8bdd09be460c63b4bdd881e1034700845b1c260fbc1f88d87043237aa4e6c455081a103c22e81331ded1156206840f0882180c2fd8455088636644e68d3717ba3e2c26f86752306349c63bc99f082e31dc4d24d2787de0fc47bf82191eb12f762cd8449081a182430184110826349c2c385c10d523e6c2188bdc9b33103c2068d819df63c0c2248dd093b31aa434e8e22939b103c708840d1a76387c70284430882180c2fd84df0cea460c4ec8417086246dc4e649d9886231dc4ec89a50b8246446cb8765031e16744694c778dfe3602221c40f081a31dc7028e110886386a63bc40f081a31dc22684591f1531de207840d1f2611247d24455881e10349208c7688970f847e543298652103c20684551c02112c701445588aa1114707432988ba0ca26cbc40f082648c2339c67308ed365640f84949b231e6c41985049b1b0ea41fe4d81881a104c6c84d498f42057a693c5c31fb10ca6207840d08c211447c4432386520c8a62fc67b0cfe0a6a584c5f51a4d285e06680c9142d284658480cb14210106020846300c1011e023802518bd351e7668ee503f23742293cd491a8d1496256804302d113fe27f8e990a4e3c1a27fc5250a463a8a27ec4fd1cb213ec73244fd89fe13f477f4d7ba4d24992431c59b191109ce139804a835707b4022911903551516431854499ef139c887921698eb210c2ed4c3b806e44aa5eec69d13dd21f60cc8c7490a300dc89d44818c2e117c85642b78902214415b402180420182439c69d17551f9e69087b58f6a06240c18a628f6b2b6c0c78a0a8f671c8c29e4239847241423d7c617088e41f2376c3ad02c11a2e492820103ea3b12338c3c3073a0b3c1f9816f0ffd0cd61c983348c57032c45188048c53024443e45f1876a166c8cc45ed87b21d722f5c5c507ae05f221ec0ed20860d3446a405d8042017214bc0250bd906ae022805d83da0182015c67100ba18a4312862b0cde17dc39a87310ca22f7461d81ab1c0a3ccc7cc8f9d0d6a1b340128f9b1ea23c6c01587af1f161ac4356826d05160a5c7a341ab8ca21cd42fb866f0c4a18a402e8bdd187617ac0d586cb1c3611247d2843d023e3aea2f5ce2108923ea421e811f1d7d06ae32887350bee) (ReplayFast.packedGroup 6 0x2a6a1f7c18b032227e2017c1970c4600bc2f943ab9066207214dc22905760a6a0edc3e1230104162e4821c8017002c1d581da8027170c3ac400b8016004c44a40d787be1d7a009c0d700260eac389854e81af004c1638c9300260eac0ed84110ec6145c1f782c7020a275448491ff19a216344f289970aae035c82143ef872a004a10ac5cb207d006e1ec801a80270eac0ed83ef0bf6004c266800b23fe085449685570b1e1d8c20945fb8ec617ea10ac15d042a1ca22fdc00b11a5179e1d3880487df18242fd85a907de16a48bf85e70025180e1e881c8828f051c1cc4473875e41b2207c3d90eb510360c88804802710341d581db0ec6004a206c40d081e11ca28bc3ab09aa076a043c087095d11c61ee817c82d303840b4444b8a7614aa209c8d312f60fb62d7882a85b7155c238421d813a112a10ac6090bf6169434b41bd874e0872082c5b10b66242200dc3af07f1005e34483ec80270eac0ed8215138e002e00583e50b96006c00986e48017004c00d800b020a104c16d801711d616bc3018767130226ac4b28517037a0d342a884d50e69002e16d801707be1c8414e875d0b561d9c4d589650aa2135400588b30f83163c415400b8036002c1dd89408e6b1e943d38fc50f321e44429831f0276176c45980c70b1a0eec87e899e8c1b0d9c90342db802e180c00d801305b60d8408284130a2e1d9c447904911661f044d280cb1c8d0b6e16d838d111e41243e088f08827103c20985c70e3e151a301c1951aad145e408898b01de239216dc01b00260a740838017111e412469087c1210506f682189670786260200bc3d9002e0b046c6801705820ffc1ec801b00260a74083895912ee002c06d801705822644301834706de202c0de85ed0ae60b6c28b85af0e6a18344c588e5130e257c2a880ef074a18aa39ac89b118e22b445488c10aa210f228bc40d0826145a306c8110b5e163c30688e112e2410c2a884d501ad183606482cf195a39340f18e4a85b7246446b8911113e243c1e4858f1ad906f600585fb06de06f430180131016006c06d840d0e661cd428d894f20a6246446b8911123e227a00bc3d90dde0f6414e801b0026041c4ac86090c061ab43af857f0c1a0b6c1d78609002e0ff41cc82c7046125de304801b0c1a005c4bb49918c12006c30680171ab625de0a483ad200a46541fd82c706d608c46764967a08607244c5495987b21c841b2833f070e18243018721210a0d948dc9063068123ae3b388ea929f163c2c588c08dcb1b940be413f900a032c09f4941992e03848fe482b832220aa498c3e50539247e1e48d6d121d244e2b987289207035c82048db83ce377a21ec0cd087920ae2ed882b063d035e06b85da919b0f346b6470586a606941678cac8433032409d41db843226c40ed871311990d3e0a091c30e0908661a78219031e2332395cc63239e141a2eac22501221752389c71323f1086610c88cd069f18242fd91f923860d3a389c6090bf6208434ad1c30d2d19ce26891f087df1a5c8bf434fa4061a5a10cc1510036002c1a7821907de0da682480dc869f05441a7836907df006c00583ee87d31bfc66f436982a20d3c82487c0869f076c4d8876513ea0da41f48991069e0d244bb8701076a057439483090ae616940d6871287d3076c4d8876513ea0da41f486090c061e0c390902b211622844818c8b0e5216ac35689df12ee318c1aa8797123e3f14395920689ff42a4631436989fe395a10cc1db13620e841a3821906da0d8448f8991056a0efc0c783f310021e64402869513bd086610c840f081a085433989c2843317ec30181db1362054427f840f0016103448f81bd056a08641b487370cea146c4ef84730152236c6bd90e30eca27d246dc4fd1cbd0da6207840d042a11dc4e14219923e13fc73582191cfe08046d8421989fe103473d87371d06146c73e84fb13bd076e0a884ff0c06006c009800b06d208644ac893112260dbc1b280db123e076c4c882ab11b5244e10c895906d225dc0a884ff0c12180c2fd8912926317ec301860907fe08644ac836912ee054427f89138036002c35686a105920b1c48f81bd1282069406d8e748433244c4fa83690bf6002c160919307fe25040df8219125f0274871421986d225dc0a884ff0036002c06d82191ca206941b7891e92270b041ea836912ee004c1ff83fd068e0dbc1b28389123e26444978139013a240a1b4c91306d2247a489d1ff02a2006c00580dd12260dac1d484ff1cae0d4c8d789909227054410c861f8752187a1b4c2c906d20ffa382c69723f113fe27f8877119913fe063840d09fe032428d870512ed23f66f68de9091637ca1aec3a906b923c638088b9876a0c1a0f5c2d107be07aa34ac40d08261c2c2d0851c882310442068695010e3fd2354cfdf02ad0d76168835d060d153e10c86a9072a153c46646a9843206440c783951361187e1eb83748a9f0654459453986da06b418444ff8196277a0b8c08b02e1138e26a8d6e83cb079459244718322032c6bc4403a1c6411404e86ac875717941d586030bf6100a22ac21104f9100e27086752306100a1d5c3ab081e103420184e108e1100e10a899b23d61d944e343ab87560ffc20185e4875717941d58403842a138415080a905820b1c12f894f126223c413e8628875713841d541fb83f6078c7a543ab8756)) (q (ReplayFast.packedGroup 6 0xfda071c3b90e0500b62e383af07b20066456903e80230f6414e40098a361734356819d005a100c0cf8009070a0e6c1dc83b507760a744948961024e22bc2c789b3134e239c0a280110032066c4be810f12da0f2416780f70f4a337474987990ed208d40ac40098d5a146c2e68403033e0e2c47385b3001200640d0819b192e0d3c7f18127077a0f8c1ef894512fa269445789a1028a0674004801912c2038c1d288dd059e033c3cb877b1982394c7e2838304ee05d21c5c8e70af20e442bf814907161ca414e88a1024e22bc64b8961134e25f468989a0833f182c2fe819f03420ebc14983d911d60e64399872c805b146c3b1819d033625c41d791a911f2460c8d7834f12b624144908993119e0aac01681c3030e3f8c76a83f503c9146e356860b0c0a06740d0851b135a0ebc8d488f9230646bc1a789551236263467082ab005a070c7f183d913e21aac34f8f43058e0fd449e88d3129225ca201c60b0c0a100a356c60b0c0a1d9c3b2851b13e2100c1f3819d11fe1ab44cb829d1192049c4f383a10f120ee41da893d12e60acc4c5898d13671c84677498b878632ec22b4789853a279c30585fd1fc623ac2bf870111421d744b9898d0e1a262a356c8ff07ce06840cd838507be325c4c689db069e232409383a10b261ab44f384571a261e944b987990e021e240ab46ad8b8e1ab21a7c60b0bfa0d3a4d8c349059e332a4d5c3610609269638080dd0615260e1a4821692e31d9c3b189b28a3717c428d48f9829623e2356c71f0d5925a6273872a86bf0d7c4b848b589be22d2492c5b32085245615283f282c716a40b1490f819234020f7cf2303de3cea47cc3d7075e3f8a093cd2316da2322086c10d025204cc09a8db2821b04346fd81271b69043608681251d0923d646188f50232049472748f5918636d40888dbc918704a4099811d1b5922f634e8e628e6b1cd46c046ad8c1618143ae86ad0eb122d62cc90d28d171a2c4928edd03ce3b3a452c70f18b9225e38789908d5b0f8c35646958b7203bc487451b8b36146c1dd91f90bca059c25591f90c1617f434a451b914a002400c80db112e146c45a88bd11ea230c4d048f58b360ebc8c191d5235e24544f0898302730d6409c48c38a36060c06486050bfa002400888c309be138421689bb201e396472d84451cbd230e9008968917b166c45e85590a9a46442f284e1137d22f606781831cbd22d600c800901b6146c44b816b114a166c00888bd019a22d48c888c3020e03bc727451b8b361bfc28c851b220d22d62ac854d116a230c2708882912f166c47a8211112d146e28d89aa91eb006400480db114a166c8c891d50bc226942e288f511f22414064854d194a1a74747451b99021bfc253851a9357182c2fe8c9719020ee434b496d9a5625f24b4c76513c123764578c63134122960088019133623748db896d020e03bc4d28969057a153445281831d3526962cd800900321bfc2b780db10e1267e37f8fc89337166c108499782920eec7f148db91b63b624c8c2cf1969262e1a48ce4930f11d48154981869233324bdc4d1236925de1ce82b506aa0fca4b8c1cf2049259e2218e0092cb0f5c2e281f10bd6097c0a583af0476400c1fd824d028d257e2e2887a899310c42644685845e1a124acc3e1013a05e24a7c4e723bd22b6456875c92670eb42ce916d126605924a0cfcb03e2082a2a0c4f101f6150200ac015001e19da499c5eb0016097a496d21704ba07222f9c2290be50a6e114829b057617ce14a8fe10be6098248fc4310a5d24662e185ec8a2b14648738514922316a48fc921111663422487c1890786235646a81729213170c2cd875d115a1d7a395c5930e5523c627085e48e57033c39541cd81de073212ec8330f4d008622c8020849f093c12e839891d71d342b985790eba3f8c05b41ed83da424a472c02708b20114499400b80ca00c400548e19f96235e1c2816691a70ed4463c70115f518062ff836105a218042fa843e9183166c2e283bb02ca45b4910888502fa019400548b387721ee4675874f0d1e1842456c6570e9e19ec07241f78e4207da454c0550871227e33d86590c21226e27385ad0a5d21c64389186912b16cc68e85da8517196c145832303b1224e01a84ad085a2226319875090e719f403484848017002c7e648498016323233bc00b0ced177e00585de81ff002c07f482b8016212223dc00b08f5027e005809e8bbb002c2ee45a78016169a23ac00b08e9082e005820a816f002c05b443f801610fa215c00b0855088600582209023002c90f46fb80161bea069c00b01a501e600580789017002c83446f980161be2072c00b01c918460058610803b002c00e48078b8e1c7c3ac47358e6a37342228dca8e6b11742288ef685cf129c8bb402185ce201c0104297808a0a5a389c3ef19fa28a233accbf10011946350869d177905563508872817f02fc449838502c9053e065815480a3002c1ed822905a23f54050814f003e315c00e805118d10906328802b0ce9064e0c9924d145206145514081834a090203dc00b00f60202372c00b00fa2222304ca17142117ee2fd8b310aa22cba2fdc5570a9a2cd228bcd310a2d17ce00586311af9153e0038ffc8a2f30ac2a68c2e8827155c5bb44119a7a10446e981ed1db9104610281ef1b89064e0c98187031a288a0c9c9f90326) (ReplayFast.packedGroup 6 0x1bea02ec00901a5016e004807880a7002437c404f80120392025c0090c210076004801c808f1bfc49a40458312410a020c225050100c61ce898a804b0f8465c4023875e20aa006d1d123921d62002c0251e2e008c780800508b63c4a002c0251e2e07b40028023004a11dc0204005801a3bb46eb80251e2e3c4c002826d008d00160068eed008a3c4c0128f17000a008c7808dd7004e151479086170096120427a82571bae00140968e67227e38dc09b812100623bd41358ea2809700140128f1700463c0430b8ff0801b00940e54005801a38bc6eb804b1dc207840128f171a2e081410382011dda3bd40028ed2809700940258f16801b009478b800d1dda08146eb400d804a3c5c0068ee1009707d46eb400d804a3c5c0068ed30402375a006c1e1004a3c5c006886d0a8100360f080251e2e345c006800300a6016c7218dd71e0e081c77a8253009e0924025404f84a606dc0dd82f10bea17dc14181d904620c8a020cdd70082345c0f080251e2e081477682071dea07d477082011da600143628e2e800b18c412a8b030372001400182f905e2077414185ff04620c8c0eb4041809e017478380231e02375c01380251e2e219c1a1809300823c32049c0931c6e06740558eec833b219c1a188610d62017478380231e02375c01380251e2e44f4721915708763c7c33082731dc1024e0118f011bae009c433834300ba3c1c89f8e43087619848af8ee080bb008c7808dd7004e009491a8f1680830104721915704e1013e0118f01004a3c5c30b907d0cd23c1c0128f170c82078a024c2fd012500a63038696804b375c0118f0103563c4c0278f13004a3bd40148ee100463c048968ed30e6e3c84144880d0f0e0a5a022c0a91c8500a60148dd7205e3a8c0908f128047375c022805d1e2e3c4c0118ed3225a011a011c05d1e2e3c4c0118f0708d6449c19c402380ba3c5c01181e103f2079c7768ee1041e195472182f70091008e789833900463b8402e8f171e2640bc023c1371de9008e022805d1e2e3c4c228803900463c3489982871c6e38bc30e823d008d008e02e8f17096e008c721405d808a09d4220805d1dc20a2c783863f033a010c7908f1303523b4c100885b026e04844308ef51d46415402b832f122e408a0cec2091e1a0174770828b1e0e12dc7218053033a0a32104c275008a3c4c09082131d4506a602e82091dc1017613a8441008a19040fa820d00ba1e043bf901b20aa08e420f81ed08d212a42538f131e0e38dc71786df03523a8c4288ed2847301741a1886703ea09d4220804500863c8430a915480bb09d4220805d052e3b4a109c0bb0072107c25484a510d2411a02ec20d04ea110402286371876084c776805d1c6e011410682fb012638bc31b8c3b04261b247764209808a18dc1068209187506760ce8f1f047208360128ef4833b0a2c7838f13026e3bd4106819d06730484751419d833a011401c80bb0fe60cbc0eb809f0982390a145c27508d23c341458270851b1b4c776428b84ea11a478686d31dda49ec28f4275808a1eec332873884e31aec78f404b8516012a136c6410c7a3b8478f805b0473083443641ed8d9e3c320f1c7a31dc1072e3688f16809f04b4733404b89823c7a024c4b71e1901167338f13025a375a014c0291de9008e0118eed1bae079c22680a5052e12d471b87811e3e406c14690ef035238ba014cdd7004b04dc78940239bae013c78081ab00963c5c0278f010c46009402280491e0e078c0148e370046390c88b8f0d03da239482c8f1f090e122c11990c11c5d012e0278f0100923c1c364804b0d7a38bc13692491e3d013e02280491e0e078c0278f170396424c13a8f1f1c86455c23486d31e19072e01287bd0d62406c2bc91430472110471b85371c5d013e012804500923c1c0f1846b009e0ce47218271227a1e043bf901b0d6208e40e58e2f0bd214dc8888e3686730124783915703da3c7a027cf1308c2013c786402384e2078c31183390472008c71782330956012c2fe8f16809701140f1845f00961ac42bc45fda1823c7c0d581ec8957121c25588e51e190ce63db8343227a06ae22e8f12809f01247839117054244cc05640498092375c2288f128093375c19c864d009e00942fe8f0d009238dc01481ab0c3a07b41368e2f21de3c7a2fec0250672193402781e3096a3c7c14b864f0f021dfc80d86b10472072c717826d2155012601281e300921dfc89e85fc8093193435880490bf90ce60278f170c3218146eb86d300520ce478646059e2e113c78943399c6e013c0f18dd70af21ac419c85fd814e390a2bcc0250efe01820f6c29720b607b22a0c6b31e3d147e3638e2e89471684251451b87763502251c6270c4a1d22221c17b02f215cc46b4007800e000c085401f829a01e400f429b853627dc0c78a888537060c0c48a1283a70f6c114829503a60ee414d8079029a319a14dc3b907b608a400f9029053510fe2a4889a829f164c0a7440388a2110a19ac38d06690fde153862880bb011402e41ed808a07b21fac5a1133d0ede2e485408723265c4604015800e00521c5c18f101107ae1b081ea870716fc6b142e1894621ca0e2c3a305c106660cc81c4869f07c43224301878e147a13bc3db087d06861d187fa833f0edc180419b869a316a0acc3c716cd049e1ce8836821f0f3c42c40298052))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c42d6858b09c60f7a138c08513e62434480423b810a102c2048145089a16e40778277107a21143bb88310f5a08ec0b9837f108e162c2c888cb135e20844e7423b810a10140c588cb23fa031c90886e904e10216144835d04ea02141398281052e08ec468859d22de436c1d6806f018e0ddc0a089d286ef10142058409075508ee1ae827304760a021aec275010a0a5c47882890a96271475888b684eb09d4144d1b7050202148d589ec84eb0a242dc835d01de0a5c2c98281080a102c203852f107a20c413a850286bb153414b4289852e23c41ae88ef0a9a0a221aec297010a09cc140854b06ba0a261398281052e101c204825f051217aa1aec9070477127c1bb8918810b0a0414b840508161d0404285b70476050c2c9828b105e106c22a854b096e1184282850301ce1c3c06380cf0dd217ac471835d11bd1156140829711e223bc2f580e70a9a12da20dc0850b6e1d0414b823b0b26050c12b87a507a2142211dcb65083602142db874104e60a0414b84f511e2101420584090b3608ec3438d1f08d2152c22a89b919fe44ba234c28110c61ba411d86870b6e0a5c202840b080e1024281882f106a20ec145881f0a5e051424a80e70bd623ca20dc0850b6e09cc2038409083620bc41285408837021423485b704e6101c204841b10821de42a04469852e1644478854b0bca22dc8f789b888370a5c2c480850b6e0a04202840b080e14b438783af10c61ba413880c721b646bc45540858e820a0414b91b70836231423480850b22272c8f785e4810b46dc14081dd11f605148b7806f04e6101420584090ff2207c24b80851395106e3a08273052e101c20481430b2616ec12b88270a810dde34c870d06ed0a26073808b00c50a0614091b713520a244588143052e164c065840511e226642a5840b0a0a20bc240828b881610243a085b70fed0a2614b91b7050226a447889990a961014205815108360a2c41e883105121412145d1b7050226a414589b50b6e0a5c47889990a96102c20382770a5e23a407380f30b8a11c2145c281051623a428fc3e50721106e2ce82970502031c066841b12c50a2e14b91b7050226a447889990a9616e413b883d10620a2a14bc51f05020a5c4da919d1345147e8ff851e86ef102c20384090b6a130c1bb852c88c3102c20384608a3f0a5c8d589e2852f0a5c140851f134615bc458451f852e147c2e281dd230e22fa28fc51f052e11a4478840b080e14dc47788f7113203641d688df235e238c2a980f30796225c3f7852e8a831a7426145378bca133428f829708d223c41e8840708121a74261882d0f5a20a43bb82770392154c13e451f852e46dc462856f13ad11a68db85b70b7e23140ee88fa852f147c8db88f123fe275c4de8469052e259447b42978b6e0f4414b85088a3f0a0428f89a288e311c44bf451fa36e0a044d485b711e226642038409072e23a41e8869d09a6130c41687ad0a13060c0e444b78e8216dc19143ab8b22125c1d58504896b102c204859321ca179a255c3cd085512a641187a10551129e0378496894b16ec3fb4481a3d626d2191c40b080e0c8a23dc37709950a068f582810bc911d607b8457207614ba140c28109be1d944e9446b886e10e42fa8003085111a62ac855313ad118612b9146883316fc3fb42f9a21e1412140c76505010bde34386e90a350a0623084d105ee167490891f90dd21a1c140856f13c611a48c889ec85030bdc8fc868724221ba41dd846109a2167417c84050816102414081f50ade10642c88495103a20cc43b850a883310244c28953012210648c889d688d3101420584090b22152c24a83ab0a05118626882f705f20f0c0b588f1138a09f41dd81f50856253217bc2f705f111362dc8277207614aa17cd1eb0eca266c48342f78eca0f0c4788405081247ac46889c50b3606142ca84d70be225e48c889ed05f210ac045895d05ee26540e9894300ea463c15442f7880a102422b80310f4a1b3417b443b87420d5c86383108857024417c41f587c607d21efd1f302c9049e079812686871ba439543398b26032c6c8838a8647095c41e852e85fb166c2f142fb892a41cc26142f9880e10242de901702e9074e15d81d285ef206c24a42f1828a102c20485710f5a05ca14bc7a70eee09da146caf902e60f0c4da428ba35616e413b88450f5a14ac202840b02a24844374850305131644143c99d240622c2140c3df03e909de205840701de14ba13ac6e910c509ce26685e484e314242af850c83f70ed4380871483df07ec0f7409f813e0602136c2d1117109ae18887bf1321095e204840b0fe9094e0ec90eb00d909262e280ff02f908e62538d1e817f052405f858684631a1c8fc401987b20ebc2d2801884430dac8ff80de8427470c9018b0923f1083e04e8298841b0694768420b841603240668a66841729040658bda804718b433e804a8013002401141d38012074a00fc009003d00660048018805b0024016400b8012002a104c009130d081e004889e840b002445941f9801224420fac009121107b6004860083c700244a041dd801224ca028c00900a1076600486e480f7002403d41cb8012212207fc00901fd06ee004882a836f002423d409f8012027a0d5c00908e906a6004820a816f002405b419d801209da072c0090855034e00482208127002440840798012) (ReplayFast.packedGroup 6 0x2141ef89e9009208ec0c280e71202172c1f28fcb011608262da840b080e10248ad90450e1a1a6423d85348063021402491ff192e32044d783b90062061448081cb208a24bc58490aa806302148ff89af192e0ee449f82b3070a1bfc1c390370b421ca44ba8c8107be27a4024820912020f0c018898f0e4242141fb8957035606dc4e7894b068e085a104c08523fe26bc64b83b9127e0acc2d0872912ea01240e58783139e263c1df8982835716843a68749070e1a4434681ab041213ac0db40b38b6a102c2038409104a20ec29780e7016614b4045870d0972132a20cc18520810f7e38f85c7010a1d741c283d907c626bc4ab83df010a456c480874d0b4a273c024818509a212aa1efc08504a62774024871f0b8e1d741ec89af22b624040c2872f131e1ba44c0870112e9094e38f85c70eba0e1464b423b809202140c2909b120107ae3498750831b255c1f180e7078601240c28085053a27a407b898f0e4207ac306897512ee2472024c18d010a232c9018085031a08ec4ee8049088608ec129818d010a273c1ef890113ba232c22a8825083227cc14e880707c61a644ab85bd012225ea20cc145081610243a0841888ab47e434392110dd210142058409103220bc24e850b00de031c0b143df831a02144658fef010a063411d89dd0092115423489af08860f5c2e483df07e111a6042818d08d2232a238c77d136111a648684618eca27ca22ac18d010a47f446544438a9a27a217dc0ff02f10a362e48093030108ee042818d0ade232a0c6c049031a08ec462854905f508ee0c6828d031a004411d442d8aae15444eb418d8ec615bc024818d0aae278a0c6c0490ade10b40c6835d900e47e432c844c831b16bc486835d028a110c0c683ab0645110e7f791f9095a1a1c90886e900de47f406384050816102468185cf0ba61fdc8988ef9105e47bc22189c8889b0eec40381bb0cf607e2221c4050816162c285442da3f210142038fef095a175c77b441f883e13746c184ae8757155c2a889e30022275a1aec8fb0a9223da191c9a90a92268a17cc5c9013205ec1d588e085c71014205858b0a090126024876306b90a061718eee80930214191835d009227a4042828123fa031c3a08085083624040a285bf104247fc0428405081610244ee825305f1106e2e483f107ae3fbc8fe83df801605f2143c699050d0eae03b809286bb0c8c024835c84af095c41384ca81a313c407d80d121ad0d761d5835d13a60f7c41089b487bf02143b389f286bb02141ef841b242247e41dd8c9706ba12b47f743df8776325c1d5808508860f7c2c5825313d210b44d743df8776325c22192110dd20214202840b0a0620bc41283df100e004434c89af0b5e0a1a221c9c913ae268c216c5c700310f7e4d4882113950eae1dd85a9010a10142058409090e47e49088c970d0e1ba4292825307be0d744f483ab13ad106e3b389e887bf121c1298085080a102c20489f313c60eae28184d91b2a20d21aec6f50c5a10142038807040e3e2a191c08511960a3402488c5064600444684323810a1d8c4654287880e102426a84c284a7021412989dd0b22273a13ac0990885094e2c5858d1391026604c80950039091e205840708e904f606c83dd0b4605e47e580f90afa0764129829681b302641234049809203bc09e889901b2039c84d823b8ec6234209ec0d9009208ec09e876704e909de3b189e284eb15bc4d1413d81ce03bc19183d7197a05e40be8573014a3fe2024c0d90b5a08ec20584070a5e20f4422879504ee0bec143832307ae358465e8347054248448fc890d00ce0c5434191fd1fde1ba40248687018e01bc09d813d0ba209d44b58d5f126d09d68fe9211080a144c13a8f331246250c0d28978864747fc47b42878476036417d8407081616b4297883d10360a1c20291fd0ece48444d185131df50a1e0ca85d10bb210142048fef094e0a1a17dc8bf23fe0a363b388b08517172c00c4277880e102c2d6852f108a1e543d68145089a062c0b9837f064616242c68277117e47fc458427784ee268c41089c884ef062c13b91ff051909de0c5828721b6031c09d81e3868e0a4a06cc23b010a232c4ee828b13e6078c480844d0b7209dc4d7883d0b46436c0638ff900de0eb41ec808501b225d468a893f052648443a783fd068e1ba434382a11abd078e2e583e50776078a14bc05d21750a2e04291ff05031d944d74271846e0ba211dc08504e2232c140823a85130eec2d4889302c600e4021842d0c5e146a140c3bb0b5213d47f784ad0802224a11dc08504e2232c11d8289050216dc3a0840508160a2c191882f0a0a044477d4289880a35a2140c5912406273a13ac5b70e8210146b48efb02320c8a136c36104d909c63b1823b84760214202840904e209d448088990b5a06542c588e9104223cc1408289092e01bc7f74289810a133c4804281880a102c2038819103a20ec419828084eb09c40428405080e102413a88d113e616b40ca858b136a20841ca83ad13a6250c8ca84cf12ba1a2435082fa8497187c12542818a5e04442824271847609c446880851196162c2d6823b11321014205840722b61c3468c883d0eee20c442b85050bb6033445383b51216133c45d4275a08a1a648ad870d0816101c20485b50a5a21043bc86c3099502260e1808884e3101420585a90776)) (q (ReplayFast.packedGroup 6 0x1e6404987630a35024e16a87290a8215d4412847f0b5e1724261842f0f65023e0658bd0805f0654017408d8b920344046807d00ee0264049817a811b172406880d504ea024c04c806c805f05841988d2123fa031c7f7806f077616a48e1904f23f248443948c970d0e094437482bd1a6a053405a83bd03162aac56a8add15362ae456b847f06421a8c11283a30aae206440e8823056e221c41288330f9a1d5c2ee84c30a0e143412286db0c920234047802e86630b840b08191095905862e38807126234842d48fef23fa488481c84f108d103561d980d502c10be611282a70fb10b862e491f90b523fbc91082e1017e0be20dfc763184d01b67e5838f00da2382019c1bf006e00cc0b1428d9d5e0a32124c55704910cbe8798331065e150a0f4c1e91bbd0a3608184ef051910d621a866b0e46198a2f1c8db1b9d17762d791b483d335740f4453da0862e520f4cf3f03d23d820b4c5430a7a423427481688ba3163c16d428d82061d8414641ef83de3c947a081e91ec516c638c85b082eb05d48548d648b9f15d42b987b28b631c8c39984430e95168e8438daf1b9204bc6e8414d829a1dd20d6c1ad0c8e3f722c3c763160d15e6059873e8aef15d41c991bf0a790b0e16780c9058503a623f809101d115c63c88812860f1c04183455f85a21c9c1ed836122420c1e1838b3b208d151684690468a83110c0ae453789d214f402c90908a5f24c453d452d95ae2ae46318a008a4b163c2c58a5e8a3730b45eb8c6314c9144e60c8a5b18c62f32012c229004913c60a688d883d70ee437e81ea84f709ec76d43938aea442a179c39305e50c0e1858733060505a62ba84f102d1140e335866f009513ce2ad85571879027e1f0809e89d70d441ab8bca80db15dc03644b98b1612e2271c2d7197112e62c68c48896f0b3c25ac1c3063512b63b18a64805301348b1851b0bf200a2255c00f00060382254c76318a1129e3b18bbc894b3204645868d01c911be7e2839d06ae11ba24fc3b9192d127667580b6892f02dc6b5447599d6411423a915a890333ac10287b9036e1c746b5447b8eca29fa23ac717036d11a61dd888f192e0382230c0cd02751156350907a88871a4c347804a88671d9462a43438ece0d0a216c2d7057910ae1b3870108651066350897a881713cc2c344098ec629fa203c763166d1016340834e87eb1d945f743df8eca2bd2018c3c507862bd2017c031005d06660188198800300c400043ab806221721bbc0c901962f9a1bad1450ede21fa1a1c76318610c8e3b18b7a86130f641ba42f18ec62bd2171d0a9063d0926076889480cb0f7412480651109002e8fe800b1fdd0ae61ec9002850f0f54801426f8f4a1e9c3b487ed04dd09de2de82578d420244820901512f5091e2d884cf08fe410404886a3237508ee3b690428183030402b810a84131bdc2ee818d8cae42ac0ae41738e02350a069c2b900a70dac69f40498b42014c3a44031809200c40c8817301a606343cd87a1106608ec8ff89e300620eac104423b809200c42c78143081610243a085b10ae106360b991ff01a600c413b817301a60124018858f080a1024631818d12f205741b587290e021a1c2d289d30552250c675868f09b2125440e88330412152439e80b313d90826024803101960b8a0c6c763006105ce069818d00621d8c4da40d3831a034c008829d04760ef41f182f10856251a069c031031a012410483d9048e47fc4eb825702e61ca40ae836b0e0217bc2b985a501a618c44e58ceb0612136449d80c700ea0dda12bc18d006208248ff842c848f06340188551006213541048257009200c42c783430bb61c344298287081d08261048257009200c42c789a911d20bc419182470bb625fc4299085050f2094143432393521544018420984ae0124018858f080a10248ad870d041226a417883430646168464081cb01c61a1c4ce892b09521252178c4d50061082612b82f10b960f947e5817d0116039c1044343809200c42c7840b080e31d468c42f18ea60124018858f051647fc1d589cb13ae136406585db219a0b8a12bc5af006108ee008893111d106363b3803082e7275c4b780310092318c067879b10660b8a059c7230e32012a042c0c707e900c604280b3135e00c423040b3810a02cc8ff89dc8167012404280cb0b2600c44f987410286101420580b3105e14142a689e902e624042df83d1030612d4178893f01da0b1c668898e82e7021401889f30e8201240a1840708120fc4082808b12ae16ec35182568167021401889f30e8201240a1840b08121292018c18d02e60214024803113ba164c1ef89e9080a102c0c180cb12021414059882e831b021401889dd07be110a0b9c085006227741ef89e90a9a02140b989af07b21bbc042818d131e00c44ee83df13d201244ba8c631a261e5c0598900831b02140b989af075e00c44ee8049081607ec38a834312e905ce042845512020f0c1ef89e90b7208ec01889dd009211a44c781fb12ea318c3cb87991f8a20040b98419031911a604283df13d2115448085b9047600c44ee854d048d115611d808508d2273c822869922b6134422a4469810a1e0c4c7904522b608ec01889dd009216946438729016e25d433d8cd91301115604283df13d216d4024803113ba164c0a1840b080e102426188270fea341c81a909a8477) (ReplayFast.packedGroup 6 0x69461f838105d1185623683610cfe404c323426d8e0209b225ac35309690de62828379248d13c606684f088270e8c1588359034a020411f806f0702104a040c2b1010118461eb808304f21bb42b981f1204605f2307c3610e0206cc59d80e501fe448216dc8550f320c4416d8ac48c17410c5fc4605a3fe2ed2294c529098517ae0c8818b1411178e9108fdb23f914a629487f681ab215430285e2805f1d9c01780d50bd648340df45ef86ae0d445e145eb805e041401783d501aa0b04008876315da36348ff8cd117ca31243038c0a8bd329bc2ab85ee8a37069411f41698b1a0aa43cc816888c30d3423040d581aa172410e802e885f196c42780fb02020ee47f481b4866b0b0480142478ec61d9c5b14171839e481c19e80e702e20cd206ac02f241a0354123851b06ba16cc0c583bb192e1d9c2c6842e8a37035412388531f8a0d743b3818b0b66410c28d85a78ec62ff228dd1f924221bd437e83bb192e16a43948149005e0f6c8e18b09085b10b42d3449986be2cf2209cca902c50fa61b382bf039e31c206ac247005e348490680d506bb1d9c1ae40d5805e104c3b3920d0b661d8c5b183ed14ca01d4344879d09b2207c06a8499185a105427483e888271d9c906849f0b661634209842f89b21d8c2174413893e0aec2d9885310aa3f143cc90430ec6146c5fe805186c201421f6c3ed14c9091e01783d50582401401782c107aa00446c6824723fe104c3b18af109b217a2123c3d50582363400885b30316091c8ff8cd10ec634cc52c8a4b087a29ea123c18b0b660f541608d8d002216348ff8cd10ec6091c1e48bcb181e13642f54607831616cc2fe460590a621547e2879920860c441548b428bd3155c30245e38f32159a2e8c2b1034a20522d8c0ed0792182a2cfc85310aa3f143cc90430bb90bae3ef87c505620714175456786220aa454b45658322062c506454786220aa45a542db90a621547e2879920860c445e5402f805e004416d45418322062c50242f989b20f1c2d7847f0d420be225bc3c70a810b6e3b184b705b600bc0c8818b14ea106c57645418386341225bc2db005e12dc3b18191031628ec20d8ab48a7b0a9c11283cd08fe1a8457044b785b6062c25b8151005e1d8c2a0888f0a8d12de16d802f0322062c20983f101160f5c2e4817d01ce48541d7876314b20f1c2d786a112f620a43f691830c3e0fec1a384b688271d8c50642db805e004416d84130ec62eca209c2db005e1d8c26c91ff1772155c1d784131476106c4478ab5171646bc2b244138aae1634209807516820b1c1ca853d156915965ca85b3087914f62d985db0f82214c5c58fc50f3e14f216dc02f05b6162401682db005e47fc3b184b88827032c2e8814f0ace15943ce879b103e20cc24d85e90a0d0b6e2cf82db0ec600bc2098aed083648541ca861f14ea460c605860716e1104e8ff8c490aae0ebc1e684d5112a03b48d78c0a85b700bc0088763005e09dc267841305b6223c30f8a0c85b715048ff83af05b6151e1d7841b23f2460c8d791fd1fde2b145688aa50d0e2a4c063806f23790b6e50680df07ae15c416d8e5c8a830e548e18a0c8827054420985410c3e16c22a0c7290ae615d41b582d50e0247fc1d782c70a823634391838d0e760c1c3298546882705448ff80df0c1e178c2ab8af1037a0e5420945e382a247fc1d7860507ae17241ca857103e2460c72e81d719a6178c30446058c0a2b12307d21519a20b1c2d842478b66183c2ab8c0f048e2faa307c4d90b6622543e080ed179517a634385e88c17032c46a460797ca1c1459641c7855201d40e346058b5e1f0225bca4b096e286a300c4cf0f8117f62ab843c8bf3037c73145ef948610f452845eb8aae1f02044c353011117a63748d7284f747fc69642679c8209ec788426585923f0a116c38d0c1d06d602d844304ce0994116880b036a012a2eeca5905522d5a2e3caa5055228322d8c1bd1549168e34e8ab48b3f0044017457187fa02a41f8452f877216c220fc59f083d10ee0c7843a865f0cbc0ef410d821a168a161c3a505850bce1d882f282e70dac0b94041854e0102277c3cb09dd0c261d4830886bf0f6c1af41ed87b607b2286c3490ce113c62a88d7086030d4c18044ef81e6225a226c59710e101461d8805084a7060c46640e9830635b2049c3c1078a0f0c55a402f89aa1d9c0748093005e2e64555858d02c21cbc5c683c901da22542ab8253173503a63b380e8848f32dc821416990aa16bc2ed40e981d206fc017816901d2091c13b8c26885f34bc2ed43ed85522d8a074c169079a00bc397829d070a325c69a80e917ea092461040e98e3e171c0744169812605a41aec76315b905a60498ad5005e171c397871f053a0e141f691f906ba223c2268b09010605a21f6c29d070a325c56b85570b1a280421783ed157110be14e8385192e2b5c0658557100e1c7c2e3858d0e020b540ae87290aea06f454d8ceb0b5e43bc10385db0e76151c42b83470ae10cc6169807f01b90b6e29780cd149503562c680d4856f0aa41888b4484eb354452640938ece024a122c6871901024e17080930ec624c461340939262024c0b0c7631741035603a82da812724c4256802f1262024c0de876316c5024e1dc8931005e325c049855701a31d8c616409392621a841dc8c970b5e16342ed885310aa))) (q (q (ReplayFast.packedGroup 6 0x2f5c61684e70a0e470c4ac883516c62e843e483a323f5005e052806d005e038c3b180170322288c532878321c624bc526808b05f228ba00bc76309b216340c6915b0e1a005c5118a610f061a242d68551149a176c079885310aa215c41d881b0f221dcc2988a5f0ad6139482485a10dfe125451f8415069a3f4428e401789b2163400b85ad0aa2176c42988550f3220c415b82a906f241245ae418d8b1a12a49078d7707d9038e052806d029600bc1dc84d90ec6038c0c88a6502d311d41f2904522b6426c0c6925d066e1b52071c3b90b1a038c5328a610f06325c8ad85ad0aa2293452f870d0c6d038e1dc858d02d20f9407185a11a620a4c2d685db0f82214c42a879910620de417842938c2e0a5a0b4c58d0952483c1a185db192e214c42a85611859058e26a87c081a71e5c41d81b0814b01b40a583d7075e034c65e8d61062a47e490891fd1fde18b4052869702f219fc1cc83250099034e01780d300da03561ca814681a70ebc03683d7005e03540c883fb08120dac1b2836f072a46543b18a2b1496296450d80d314750356017806d01aa1d8c26c84a9075e163430f9183232a46bc0b185ad0bb6214c42a87cf0f32151c30c85dd1456286c35084b682c712a42048169064503561ca806c81a71a240ec406d8b1a00bc06980d5077647e490886e90c5a09d4036818b23fa2b648e180c715361a5c33d888f192e421455c8ad7158e0e8c662834d059e476a036c0d301aa09d490886e907761634017806d15b213642d685510bb6223c64b88551572167c56b406d81a6035413a91f9242218b434383bb0292163401785b300da1a5c33f867b09b20a4c2a880ef0bb622544298855077a20ec40d875b07321c34298856b093601bc0b1908500990a4e1dd888f192e42145e98c290c0e2fe2036c5b301a6035413a92110dd216a42c6802f09b2127c44784811a6201b42ed80ef10aa225441883cd173633145bf427587b21a0c10a41a9875a465206ac0d3005e035469082db03520a4c50041a98b1a16cc26c837314c2154407785db112a21541e4879904ea1c8484281a900090dce26c85b30b1a005c2a880ef0bb6225442a83c90f3209d40fd82b6802f005c5af42db81a60354690858d005e0b6c5008ad909b216b42a885db093e214c42a856115ad0b6e2c6802f028a16cc26c82db14c21544077849f0bb6225452f885306fe253a16dc5b305b6154407785db0f82225442a83bd06e61e6440282f18c2e127c5e842db8b66127c69885db0f82214c5e98fc503f6182a06ac02f0b9a03540c8818b0bd60ae48d482c7059227ec3898d590d120b8c18489ff03b227f206ac58d005e467c06a84d9052628242d6855123fe0b8c2ed8a0713fe214c42b84e701e620ec3c8853108c21c344fe89130bd90a4e26c858d05b616b42a885db10a621543cc88310ace0aa41bc829285b7005c55040d5a33e16340a285b301aa154407784d90bb62254429885506e60dfc1e4879923fe0b8c16d894f14a50b6e154880516a10356017919f07b213648ff82e30dde16cc2c680d505b6176c2ab8a7685c70ebc4508715210a15cc37e90b122fd0b6e16d8557181a2f9c171892485b716cc2ed87c110a62f1c7e2892483531a640d440d3805e034c2d483bb24221ba42e382f10ec60b6c1ae818b192e1ca426c84f085b747e434383bb094e062c8d491fd1fde2a9455a80c700de223c8d79183054e2b1416d834b1525129e26c802f05e247e4908862d0d2e1ba42548d4f0b1a176c42988551f8a20c444791ff0aca16340e48319077a0f3404584cf0582317a178c3bb0b5212a46a7834305e2223c8ff90db031646a48d79183018e129c2948629080e0f3c076835311a9171e8e180d28b3f20c466244f1985a13c45eb4565958a331457844cf977233145c540d3805e12a46a780d309b216343b185650bb621543cc83ed0b8e0ebc8d7859e81a700bc25484cf01a5180606488a2895315442ab834323fe12a2069cd4f0b1a1804069835d23fe1d8c2b28a0d15e2176c42988550ac31e64418837885b71d8c56840d38b1a062c07785db112a214c42a837307a20f247e287990c7e2ff416d80d30ac118fe1dc8c97196630b44028a648c03353c1a185eb1966176c4298fc50a52249417845298ec6304a1d9c3a9235d0b6e0c5889507a20b6a14bc5af0c01076607980c4835305142d6858d08fe133c2ed889510a60dfc412852882cf03cc0778ac680db16bc2c68ad9173a133c481401587662cec00a867703b202640b3857300d904f6079870f0ee5031611282cf0746069425a82a3199e1faa02ec0d9027a02540d4829700ba0e1c03e81d901fe031231ec7ef0ee518de07985db10861dca317c3591cd918a66a78af518a2304c2fe8bee845b08b40ae460194c218045e946238f56224449c42db8aca176c44a82db079229622b0d0430dba0722193c0a51fdd0a4e8248a9e842b0eb41ec814923f247f47f791a90526084c8558251081e0e641938560828f172c1f281f12136438c0a583af042a0a4c03581468c3b0b24641437786ee291c0668a7681ab163442980d51f8a28244928a54896b0f1c25a461787621c040ae8ceb0d1e23aa1bcc14309ce20140a780cb06f1183e2d483b30c2d08ae16883dd029632e411583b10daa183a30ccb8b063e28ea30bc7010c2a4002157c39d055e) (ReplayFast.packedGroup 6 0x2bba182c3f717250bde48682f70b0a0acc1cf804515d630240c4830386a20fcc3ff8fc50cbd0bde1dd8141024d0a3e1cc828f068909ae1fb8b88824f343484240e985ee0bba022c487008a049c5148595030228a40c7871b01d21e0c498915b16aa2de438683bf06a203cc1358b4920922dd4118c54d0c5503a6514818f0e362a8c1e180e916aa0d440768231055a1b0436886cd167e48340848e9f1d3a43047504231831e0fcc21d880116921e64824838b16e903a60fd872f169203a45bc4127808a049c0c0c76516f9049e1dd8487111e243464b92111a1a2d245518b750dd2201c0668189078616444968b78808b049c0c080450eca2a040c78c91150214cc60a40458302049c02287651fde01bc8fe80c724420eec2d48c1504622efc4ac8729192e3f6a118c5a9073e08c490887290dd226c45f84045824e0c0c0938181111e1d9464882b315ee30545f880e30ffe3f142de8044851315a40e3cfc50089060609382890302068e0c782908303068c1ee814b0512049c2438305013a071c1da82d108da1c041b08615049e1d4418385730301071e1598689073e1d945408bf10b2a071c1be843a860b1d9454081bd177d068e144812705660f9c3da8327076a0b443808361060a068c40a8290864f343c159876515022fc418ec59508750a261598689090e0eec18e83dd00ba183c1498289057a47f47f780f9029a05e41288327014e23f477481191d590c760938303024e343c1dd85a90566121c8fc92110e52325c584862d0dea0fac18e850487d70eec0a483db08590c7663f80e30ffe3f143b29041177d0c0e0c48504824f0acc1cf852308e2131c49883e522b6411434c8127031e0fac49790e314fa28e404582250a79049e38682b3073e049c0ae83b520921c0433d88eb0c6206c43868a7d14ae29e407983bf06a215341f987ff10061fa43c8831d02760b340638302824f0acc344839f024e16540e3837d095210ec7e74127949229f40938a56898f0e7c15983e70a4611c42c287b5098e282c567853386a212a2263c39f05660f9c29184710f6a131c90684e589ca14ca263c3e70f6a1614159839f0212186c74a85470ac20afc263835b0a7515861f387b505960db474b8351094f129c52b45478b0a0acc1cf854688e3121c44783bb121a48446868c970b0a1ba4403854715e62b3c5618aef0b2203342388cc48a8f06242638fc50ffe0fcc0718fce898f07242634523890e0f9c3c181fb0e5e421468687b50a4613c45054523856606c4237c3c3149211bc53e45058eca2bda265c0450de5131e32f8c1088df11bc0e44033877616a44768032854b30544c08c528463089415287e30f9208c412140cf88fe1d042ca8143019e139c23987f50f2e20bc445882719c61d5c26384cb091a148c282450b8b2a050c41887f5091231942854543834a3c9a042cc631aca0214615454186f22e7a29ec5b508fe13443ec4533947214c61bc8a2889030f8c240451d8a860e4c103874e82d30ee40a581688a0f024420c44d789ae1b8224ed0ab210912062408573240a1d74352849c89e306c455144e58362138e13b8b3e89b331bc5f844cf855a28e225cc2b5055a2c12254c2b3042d129e5aa81bd1725126e2ba868f08861d1c24e86e6892b2d8403a8a6288eb1ddc29944738b6a4822234c143231a139c6a443ed8b2a0e9c03a91fb0f961ff4339437989a216f429e43738c46115a0f1c1e3086d0d9616788a484130f041a482cf0cea02920d8c5950d1206c20fcd04522b6052c10440bd87c605241dd91fd2442084c0fc8469017a21e20b6c2bf02d90be60558f0a85eb0d2432e417186ce05c2134d14104d1098e17a826283c722a40f142f184520f6c27142979a7215544b341e38cb21e8c14c41b1855201d43ce881f0ce5065638f80128037019c00b802f0036150406a81948037019c00b802f00360be41b98365052e0f948ad870d0ece163c2a88bf501e6078c5e790490c2e30845ad81b11312179a14bc01700360dcc3b380170b1e00bc17c855100ce0d941788bf5052e2b521b9c76714b90d9645085ab05f215440fd876702c62f3a17cc767184509ee2a8816283c70c443cd8791069601b45fa401b80ce0f6400b802f01aa47fc13d82e3003616b42a882b706120be417881e306c90ade164847283c70adc1a58abd0792078c46a401b94e22ba462285b30aae301c1b98353068e2ca4164801a85c732cc171437395d2301c2d88c4486cb2f0c5888a51062b0d6418a434b869a0c5219bc5510b5a058a18ac601062106560ca819114b90be62f48a0485e303cc0778aca856f03240658be080cf005c3b180670ece309a033c02f002e1d8c15b8191031629d457683ad07ae46c4605861116e247f47f780c700de0ff48fc80670d060a843438b2d06962f9215bc02f002e1d8c62685512362302c07991ff056e16a444790db24423f6c74d42b78ec6005c0178c4d2362302c15b8aed23fe3124079855114ea0b6c30f8be485b70e941a6862a856f47fc25c80f30aa20a5e1e484d511290a4e02e85e312b1093e56f870b0cfe0c141279012843316843858b3c831b42a42f340178ece005a071c357073a0fca052c39f07822452036c3570431005e2c6802f00da029400b890d0b520eec8fc921109520d0c3948c970d0e1ba48fe8fef2442031c7ed806f0ec6)) (q (ReplayFast.packedGroup 6 0x1a745cf8757192e321c640870d070e1a3416c819d068e04ec2a9841f1839049e61786030f4a1f7c3e280ef17aa16fc1e883bb00660fdc5cf91f9192e1a1c61585170826033446a8b1d068e484a016c045005a049c5b08aa304ea0f64514904916ea032c0fd8b55042a0a745bc421581da0f242dc854d11aa0d4c15b8afc839313942594127805a249c09383d9005a1ca40ae8d8d0ae62c2416090ab207d06ae5828a19037a2caa093c02d008a049c5cf81ab009630920d5c045111e068e0d88a62824f01141fb8ada805b011409385a5005a2d845518b49104200646448a290b561ba40d18b55047a410a0d1c821145203241d285a519121ba41d7861d15fa0d640d1804b167d068e82082ab10961e941c08362805b049c02281ab039216940d18821075e00b464486e9042a282c56780c9069a0b0c3c98326842b169464486e922fe1a1c01683d9104208540258234847b1e943ef82c2846b0adc11a41ab824e06ac0e4c04b04d506ae09385a5008a0e8c0e481a3075e45fc644861d0d0e1ba411e8a9101920ac41ac81a505de1f8c3f287c90ef608fc2f3822515de06ac559423d8b4a3224374917f0d0e0ebc30e802d009608d606483a307d606dc1588359034a0bbc3ee87e31f8a1f24284837d047d068e0d18ada8393049c02281810392208410ac04b085907260228181024e068e1fb804b173d049e022812716c22dbc5518b49042a28a42de859506221e5c7e2904305c62d52093c1270392068c10481b1046a0d34604423581920e9c0d88c090b7a0f2416790430f4a1e643ef81c104e2054a104c4f115d507260d88be283470114171819383623092093c0450302064c09381a314c629cc52b83d909ca16f411d870d081e1d74352857322fe342464441a3808a0604093819304ea30945fd8d0d06f216f45cf823b0e1a35aa0c9cbd5042a29220c0cadb042a282a093c045024e0b8c53141038b761a8c3a088870f9e0c5c3f84045820606040818193008a012c5b741938206060408181a316aa2cfc15683c105ee28a40228b6f0e36064c0c7835107e620043cc838b03962dd20c9c10303462d5459f82ad05ee01145b7871b07ce2a8c0c9892716920f0417a41a382062cfc15682f703022cfc51481a303f62d220d1c18f0782038c3ff8fc520821e0c551410385ee1c6c0228103034619e42d287290b4a32441598291031e0efc10488008347072449781a28383050c26541a382060bdc38d80450382068c33c85a50e52160c159849910020a44104c14318fe0d5c0648235059e1bca0e0c1c10b4a07241f285cb020624c41a741c18206160c15982f70e3601145398c091762050c0c78351047a0c14052410383920bdc0e0892f0346072402282090b4a07041ee814b02060ed4168900110f2125a081c2f70e3607240228209038224bc2d28291056631fc1ab80c9041e040c1df837d06f60f1459c81a5195a0ba42c987e305d61f242548c80820720043cc838b05d61bfc081420f813a0afc0e7816d19ea083c1178fec820731fc06488010f32054c037838b05d6200c3c8809d020610cc3b284c7013a43620e0c2f70606068c0e4804505ee08242d2830307ba052c159871b18f60f041df88010f321f1414881c107160ed416890010d0e0bac385836110e90bae3b28c5283830c0c0e4804505ee08242d28c7f06ae31ec1e083bf10021e643ff87cf044a0f74159871b0522050c1c580c9087608d42b182cd0eca314c350827f0382321c64086870d1a0bac0728c8f1671131e073806d0aa6107c62143038f060722104c7830cf1072617b804507ce1ed410481c90b0a0c0c33c85a5077e1ffc7e284c70a09132e06482cf0469131e2de84ca86070acc38d804b0b0a0f9c3da8aeb0606302211eca7317c617bc60480c901c60b3c26c41c984120bdc38d8045047a072433c85a520021a3424bc69106c2125a0e4cd0f07ce33843da84d30ffe20047e286790a0a07241ab8c7e83930acc14881c90e4e1e641c585a507b61d945f88c53019208d427486ff059a145449a83450f4642f20e4c1c9086508f60fd82b300960f9c3da8aeb17c60f0c07187ff1f8a07243978c4a84130bdc159871b008a08f42638209124e160c1f387b514e630241a883f3060b20043cc838b2092311a104c58319c20f9c3da82b304d60c145058ab3159e10ec2b18208860b160c15980e30ffe3f14216843b0aba410c18244d9846a200211ec3e70f6a08f428244d385660efc07187650b4a2f92263c1fb07ce0bdc3da826b06ae1cbc1f382f70f6a09ac02284d3056613640648721210a321c2638367059606e476381a5036e2a42263c4c7193509ae1358ac2898f320437f84c689b30f9c3da846f1415134e1f387b509672bac1fb8bb0807700ec3c584b28993134c264434f869e120c64380b722b5131e877873a89531a1c61f449999220acc1f9876509b1125e38082d101ca126211ec3f718f508d63ef879902ae054c17482ed0ac608f411a81c488e302443508d110fae41ea216c3f7147106de1fb8b0480970f8c643842d03760e1c23881b70d0a012a238c6f5206d10b62ff86a7092d06ae37f81aa87d70fdc5dd42f7808a0eec17b814116dd0bde1dd814105ed03a620981a501d10efe15980e30eca1ca45f842f785ee011433c42f78776050417b43278c362bcc09d854d192e) (ReplayFast.packedGroup 6 0x1f34261831b044e03a417481a710f901e615386e2806f00b43da83bb028216a40a4803707b603f4168900110f22c2434b80790c6226aa07ec037008a02bc619802d0f6a48848fe83bb16c200cc07f869d192e1c9c5ea83db077605240708fdb01fa0b5c1a28b1d051e0a0c158854281ff00b402287b5006600dc5b083bb244247f456d8c2f01de325c5ea80e11fb6145c16b8203163a069475340af805a1ed41dd8141017a00de0228b61005a1ed41dd8141184a150456d402d806e00b40228b6107ae0cd401b802d008a2d8401f8b7d0d3a0f5c59f86af23622d5405780ff1692099457e828d03863b7a07fc41b14521a74064834d1cc6088477940af96aa2df45bc80f3127247fc377888d16ea2d243c8854d08c100de01680370c3e02ba07dcbbf182a070c59c40af806e249c0228037111e064c5314085924e309201bc02d029600dc1d783d7010a0a2c2d291ff235e0adc801917f07f646a43a68cd30d0e1abc3998005015e0fc41db824d229502be0578bed17921c3c5f840af815e1a747688f11034a17ea057cbbf182a31540ec8b38810b00b401b83d7075e052c8ff91af235200fc35780290336063406f8c9f117900a68fe8fef005243e48fc403f8022051a01bc02d008a2f5401b809d07c200fc61285a50096480c6198a63010a2fec1a682cf0d3a329c617884f01ce040407d807b024e30ac2c980ff0e0a307458e82bf015d049e37f84e90a2903fe2ac82da810b01145ea802d006e00fc612920314c60324025820f163a069490185a5043a256406c857b0afa03e403d803b1ca2037c029c6ff0a2900fe5ea803f17f60d341678053186602060828c2f0d3a329a029c90d034500fe344809d17aa0a4c531849505521e743e4881f01022c741f4816d183a0e2426b8c97185500de0228bd5074600b45cf82a7044a00fc61285a52406298c0a1803717f60d3416783c7038232c444582c30dd2014c61987410d3e06843f88c2f0f2e02142f3855d18561d5c274870d0a2a3352029c5a522b6321c3a4868d016d00de0228bd5005a2e7c01f8c252406298c06482a70f0630cc357869d006e0d9c58e82cb034a3a048ba8f26806f0114016878318662f545cf803f184a1a74357920314c603240a18225054e0e8c02983cf0e820f740458095021e457438682cd067e03fc7318ef3006e0b7c768405387ba2f5401f8c252406298c06481791cc63bcc84080df006e1bfc76882e51e3900fe1d18689037a298c2d483bb121a47f47f792211866031c037807723f61f0c3e387cf0fc20104045803f17f60d341678cf905d900fe1ee82fa805b0114016803f16c22a8c5be83af00a647fc1b5888f16ea28a40938b550ed61e943d587991122053c587804516c2049c5aa80ed02ba1ca42d28b0916de223c51491ff16ea032c380836b16fa16fc1e88741075e2cfc196869f06022bf416482b70eae05cc1c6870d22820c1c2858eb709f23b0a093c36b07a60b440fd405396fa01145b08b4900a60b041ea8cd1056e06a45aa8afd027228a2029cb49008a2d8459f91ff16ea138c8208b6f0f4a20843cc8c63145100fe01f91a900a62acc093888f0e52282c2d281bd15d5049e016805315ee2acc34f82a7007e2b0c8ff8aef019a1abc09388210bf1049e575820909a2282c7f782f91dd5014e01f812702a60b0402940af89ba02ba0a9c127005a054c661803f23fe0dac447815d0e521694584832d031a16fc10a876b0f4a1ea43d587990faa22440f68a39054e089434f81590eae09fc0d5831305923d320c6cbbf150206f4627412782a600fc1d7802d024e0b041ea819d23fe0adc0d483f919a6037c1a381c90b4a1d3437481cf179229245f4818d0ed5073e0db8a19162a333459841c9839e06dc5f181b1149106de64f8d00833b0ebc60a8bf1069a0b3c0ce85a510422a048ff8c5318b21d320cecc4f035206c4540412782a600fc1d7802d024e06742d28821041a07241b78221151606dc135890f0859072641091ff01be09ac357869d085a03247438e81069a0a9c5c9419d824e00fc10681c907fe0dbc686819c842b129c604420d824e00fc1d7802d0592334c13586af0d3a08340db41fb875e0adc46341ed8bce0aa46234127805a049a0e7cb2b036228620cec69d036e0ac4775419b97c62e240de8a4882a746c401f412787ee2efa01fc02d008a2b6c619803f024e2fec3b587a50f32223c53185e7027741246154127807e0ed4022802d18662b6c168888f14c606740938c2f0e4e0d84380835f0432157a093c3b50c061e943cc81ed055206ec612403f808a00b46198adb07a22f541d1803f17f60d343b587a50f32049c53180c90382066c11b8152824f1dac3d287df059e0d341dd9211192e1ba4663403f808a2f540168c3315b6049c09d8a6301921c9c0ce81b10d3a30942d28c87039e2c740dc81a51ca23b4406f86ff09d2320428a803f2179073e1ed8367057e073c19e8387037619b410f419d87ee2e7a09dc04517aa0e8c6198149077600cc39383f70d3a2e7c8fc9211192e1a1c374862d0dea30ac06680fd163a0ac41ac81a505de1f743f18fc50f922ac457c823f0116039c111851d053e3cba07ec7270c1a03f415e412797aa0e8c56d85bf07a230bc07786030f4a1e9c3d587990f2222440938a6301920aa42f38153184a30ac03786ff07ee)))) (q (q (q (ReplayFast.packedGroup 6 0xf3c34f91c307ba298c0a180c90b2a48542dd8c2f08fe127c61580cf19ee022c3748cf31f9502560b58085173e309403b808d8fce09da042c76500f301e40428c330f062b6a042c0150772020464b878315de2bac5618ab30b220ab41e0843b2386282a040c015189e2fc45df83c1055a470c0424079802a0ee403c8c33173e2f546128c970e5e1c541e68c2b185e16f4374859101de0244662825d02ed01e600a83b903120f0c0468c970e5e020429587a51f8a1e643ff807700f20e844028be9176e0ab4071408d977e09dc6274085863a2a02040c5bd1776095c625407b8b2a0ab421d404181be010472b8cf1149101e60c484cf08dd01de8e1801480e716dc09e406b830a0a9202ec5b508d1014e2db84ef0e1e03cc31e40458c360424723404181be327c72b402981be327c72a401580520054022836b075e1bbc380822c807f2b3c0c18a56805b00b4098811b1b8100b66ff81191d6500a600a91a9002a00a4410802d00822d243898a29007e03243578c9516fa46c45aa82cf069a329c5bc918316aa0f5c59f8afd051a070c7a282211cf1010600a804107ae400c00a8041007e325435783d700a600a441085a5075e0b2454591ff01be1d341fd873700ba29245c48b0b17922fa40e180cb1cf23a3c1468ce680bb037c64a83d7193e39d47478e91034a1b3c2fd85711d11010600a802910420ebc0168037008247fc8c180df19a606dc0194041805a00540148821006e014c2d283af05922a2c8ff80df008200443578c9500d600ca020c1090c3600cc64f81a51c9100ee51c8183156500a600a91a9005100de5618183149100ce5488183143100a600a83af006e00cc1eb86af192a011401d8b4916de2df457e835909a246c40148b5514520b3c0648ca716f247fc2b880df1d1100ee0228037002a1abc8d8802900762e2451c8b9317622c14064807500b900ee8d8803b00822f8c5398c091656050c4a4404180761d048d8884d044a0a9c64a83af23fe037c6698073008229240a183a7015e040c3e140418d1221341d182cf193e335c020807500f101ce5e48b1500d7327c0d28e748053005401983d702960ebc014403b950200ec6274033806e00541d7803315462b0c5598aeb15ee0e8c15382250d12460c54881a5047e1f0c3e78159235e2b3a019c037002a00b402280330e262cfc5be8afd23fa488434f91b116aa03b40e191ff1fb612ac68681d71d5500ce022802d0306051401b805300823254019405d8d122c8a020ca3914322924540894914ad00ce0228053002a47f47f79221006601dc8ff8fdb0956343402080a301da3aa471f809119b5014e8d88014808b460c00a404197260de46044037802a00b40228275007e1c4c01b818115662bac01dc68907d900de0c18a390a6229ca00ac045006e01ac619801517f60f2c01d8bd50082087408289590b5630bc073870f0d3a014c3ab4041808a00ec5ea806b002a2fec01b8b9f00ba0234020808480bb30cc2dd869f17aa30bc38780f31272014e44687770ee604ea020cb6114c60e9c24a80af0b2a1f2c3bd815b2092203a01dc045002a2fec0358c33006e0d341678081008a00545fd82cf069a2d841d1806b18660f2c3a08037173e0a9c112869f194e30bc2e4803b184a16949018a63028645743f8808b0fba3f2c161838519f100ee5b08225054e1d0434482e116c2298c24a814322a5005601b803b076a11b400a821d045e15cc8008497076a1a5c3848614802b00ec1688037076a11b4022806b1866485461780d907ba1d040a58b61173e0d84380801514c6249c0a183b5184a093c23f80af0b2a30ac23987c2807701140358c33006e485406c8b6117aa017461285a52406298c0648041043a25642bd857d01f201ec1078b1d0076069402980df0a2e39ba020c04517aa00dc0358c3300ba30949018a6301921a7490a86af00e60914022806b006e48546198bd500ba30949018a6301921abc34e8b61173e0a9c03986ff079e08940a185a501b20f743a0809501f201ec05a857b0b023f2c04580990082108c3e884af038a02a47b940b5808a2d8401b806b18662f5402e8c252406298c0a18b9f0d5e4854064869d00e61bfc04a85a50a2902561e78225054e0e8c34e83dd0e8205e40458041021e45743e8870d059a071419f8f7306ce0b2a039c0df0a2e3a3a02ecb6117aa0e8c344847f09a201745cf829314c61254064859523090176268847f16c21a2434e85bb07ba0a9c11283cf0fb2022c0bc80f900ba298c24a8595083a02ba02ec05d057901ae01b814b008a24342e583e5125e438c84d8a6303e2025403980b5126201aa057c3a7180101ae1da808b173e2d84617810b000e16d406185df015e14040358c250cfe120c2d28fc0816b011401b807321c6022c4978b9f121a298c5b08927242a309461785b5015d01ce4978b9f0d422d8411282a7121a298c1d381432136039c871808b17aa03243c18bfb078e0d34167907b22ba1f443e985630ada1d0c3a287990fbe1fb405c815b05860ba418d807300e218840cc40af874e1a2403a841910d647ea01bc04516c200b43da8adb0b5202bc01b872917f603b461985bf07a20eec0a08145192e2f547f7806f184a1a243a083a3059e01e41a691fd018e488461580e10b2202d423f84d10d3a19cc40c881d104620943f487f10fc2) (ReplayFast.packedGroup 6 0x2d3205acd3515aa02d456b40b7973602d6190854909ce1dc2059c0af240602f201fc927007d02be9018066811b0234515401d91ea0072051c3a518c101168a28044814316d426440339ab200ca036c18f00d9027e1eb8570812f0d9c04b4077831601da00bc487002d02761d78009190e1004346866b0af1026e19091e3005102661aa82ae812f0f8c39086ea812b1a842d1408d9496069450d4085a08a12fc33d8c8080af0ab402b4083854e11c203bc3c900ed020669c82970aaa100c639407f8d3a30b203dc78d00f61adc35e8fb680f73eec3648fb880f30fdc51340778b160922039c06b00e600dc55391ff170a1d8c5c58011170e00ee27380ef0aae162c0c585b3028a13542ed889510a621541bf8fc510761fd401d831880e701ac3b38b7e80d7223c493801a80b7062c0c889fa80af0acc50e4037806e1d9c02b806b006e1d9c02b8b7f0516016a02bc9270c3e015a035c0171705016e3b18b8a80af005c5cc4051854e115201bc051006e015c125801a80af0144145803780a200dc3b38057121a24c43c1890b039628fc5e98bc122b60e6c5e880f30e1a034c2064057802e2f3a028c051006e1abc8c1806710421d8c5258b0d032213543508f0b09ba2f7c02f8dd480a300dc3b3803e80831d8c525403f8ec62f5a01dc4bd087d00de39485a500362434033401f8786007a014c3cd238100961c08cac803f0624225401d9cbe391c0908dae802b005400e812f026e36e200ece8f0256388a00acf871d0e04b46ff4005802a03d400a83b9000a007c0a5801d04520aec0ed809d07c2009429f85f3052a028403f805b0cb6074402b8443013e098c2b98d44803b007c00a8395002a007c8e18005005208ac00e835b20921ca42c481f9006e010401d8c7d00a201ac73b803f23a230cc34f8e8080d71e3c14880cb05d5014600a8005003e07e463e80290456470c1ad9049006e00ec65180410e5215cc0ae801d0e020ee412a830b059a0e340be80e7142a00dc42684b50fda200c0288a63186630ac34f80cb0d5e39e2028c2910742063c1f94041802a007c8e18005045600a41ad81f9006e1ca42c4801d018e010401fcc91007d010661980410d3e2e7a020d049185630cc0ae868f0e521bdc3808041185e0b5405984430e72194c2e7404180e620fc49c403f85220e840c786a907e500ee65180fb0386326200fc015003e0b1c8cd8004803f007c0028015007608a415d904900a200fc1ad870100d500fe00a80050076007c11482bb00a2010482483b90dee1f6c380872902ba1a3c0358c850b1215cc3f38cc3007e298c5fd8c2b186603b406585bf11aa145c27e80b30aed00fe66182910de60e840768077018e15140ab8e950f2e07f401f407780ee1d9401f407787420fcc72a87ff01963f143b58c5280d73f741b6853906620c3a028c0830b5248447ee819e8083120400a403f856a2ce201dc01f000a00540148701093e48443f3803f190a00741ad8cc3006e00ec14883a107e61ffc4008fc50f321dac1c58c52807f1c040ae868f0e5215cc67580b70eb243bc39c403b973e298c6198301163900de3798bfa8053001400a82c50e020db429c830f035a0b4c041807f06d1007e0028015003e0aec028401f800a0b4400a83b908561c041b0826d167606cc24f815d24220c1c06e868f001e039439d848f0681007625c8b9f05562c72002c015000a0b1c1438015000a470c163839523fe037c00e8be317122b0c01b8276803b334400e91ff193e0ae4357801f005228e4559803b176e13fc3b54029869a338401483a50082060c01f40418d3e3a0474382ab06de2a4201fc3cb059e0d343a080ed0b7e1dac11d826f0eaa3a0200ec03f003900a652b8a7314161a7c07685bf012225ec80a8382803f2efc6278cfb04ee2bda00ecb93010a2b3a001c00301b5001600a800504520aec00e8bd5184a01dc5318595090230cc00f81d317f60d34167802903b60f8434c8295194e10bc617402994c62b6c3f38cb70ed5007e531808b013a2b6c3f38cb7156100760028015090231fc03b8015000a120400e82bb0452007c0a581db013a0f840128295085e03044ac401f8de60ee43f3849f19d6037c64f87db1cb21d9457b8a8118a601ac07684fb05b5007600a82bb04520ee40e983db013a025c04d87e7003e0bc4814805b003a06d413081d5035e3fac3278411194100160028bd500f22fec6128b9f002a01dc53180c9005230cc34f80410d5e01ec24f80de80f736e40998e8e808b347c1344041973e00a46198bd50d3e1d04531859501920e940a1801502ae1e6c3d087e10586127c06f8c2b0d5e3a3c2dd84f702bd00a600a8169011a2b6a002c079000a2f241a88b890b06005415680771492063c1d083f310021e64402849f17d1001600a8077000a1ed40c781690521001603b80790b060054002802902d21d9404040299566282c03d8aea800b01dc1ab8079002a0ee40b580290ea6325c06f8c9f008233ac022809506e214bc290829d100e1ba40f082c5000a0e341c790bf0e961d343ed86d90936081c8778e590c76396c73087af10ca1c42014c07706ae01e400a849f00820dc41628029055a31ea04ac095172626c42de81c70fb902561ab839d010a0b3c4d880ed0fba0a240b7408584ee302203cc015077201e43a08095010a2e7c5ea8c2515b6)) (q (ReplayFast.packedGroup 6 0x21e02d85c3114228841e485b9031214ac7e287ff0be2287c11d80e30e1a00dc02b40859c3a046475e408383ba0012004c1e71dbe002478840798d963c62004c13702423bcc8178ea0800b002400240778012300a039c00915dd01ae0048ae480cf002460e405b801228a2028c00914d501360048c428097002461b404780122ea2020c18f0306134456a40298b7a00a201fc3a1218e0e2a01dc59b040900de1f19158806716d4273854b123d00be3b28a0c803716640434019897614d200bc349073a2542004c0172306005c01983ff0066005c00d802f1042002400c82c700d6024402083af0322334c16091b1007d00ce00b801b005e002400c836b01220ebc8ff80f50b4a334c3a68737006e00cc8d4832e806f002400c801706d60ebc00d802f0b4a1d3439b80f519a62084020809105820cbc0c8868a8067006c017801903de174c0f484dd0ec613ca004c017075e006c01785a50e9a002441091ff003246a4019803b07fa0ffc1de83d70e6e0cbc2088587006e020c692804b0b1e03240458174807700cc00b91a9075e006c01785a50e9a0b7407a8c87037247fc41080df0012006401d8587008e02745908ecd0502397a023c737065e012c054804680971abc21a8b2104cd011e06f847916423c3c72f8f091ba2118c105403b8066005c8d891a9003600bc16e80f5190e06e401d803f83be079201dc033002e46a41d7801b005e16943a682dd01ea321c0dc8737065e1a2a019c01723520ebc00d802f0b4a1d3416e80f5190e06e441091ff0032175c01f803b0bb2175c00b801b005e20841d780190b9a00cc2c3809f0d5e1a847da403f85ba1d8c0c8808c80771cdc197833a806f1d8c50d401b8032005c01b83af23fe01ac00d80671042169420483770e9a0c7c374879b0fc20b0c29480f50c3a0c8c20383a3034a0d64177401b8ec62fba00cc017006e00441ec801b10420ebc15b80d50096249c00c80f5080217ac2d5868700762d1c03983f7158100ee01d8605146e155c0b1403b8bd647fc01d91b10b9a011c01f8b73154217f45a9403f854600fa023cb2f0bf62a3c21e8b12807f08941d281a5047e1f2c3bd831e807701e4504401b802e09d400d40178ece005c01d803e802f00ec00b806b053a0e1464b8bd112622ae43978bc109aa01da01dc0510076019c00b804d095a163c18f879910aa16bc3b184d50bb6156c2ab8c1f008e30b2026c03b0b5e014403380f5048e005c17083bb23f20d7464b81bb0d0e0344391858b0aae181c2d3804d07b61d8c26a85db10a621547e287c50fbe104c58f82bf02e1014601d80670322480c256404d817a058201dc2dd002e1734906872f12620a741c28c97005e01342d2874d0dd2480c2928051011e35943cb879b1f8a1f8402d90410075016e1618ac680a32804526860714bd005e3b380370686173400b804b01ea2e745af86a1044a0a9c0288a61032202142ea8ad880a3012c5ce890d07762b64026884a802f00dc00b8c22809b05043f3403b971a181c5cd4037806e46a401d8767009a00fe01f8066809b013401d87670ec629942d680510dfe32040338c870d1a15440c8805b0f82169c26d86cf01ca307c16c85031e1d0146026803b0ece1d8c53285ad01a215240b1403b806e0134025801a806f00ec03580c1009a0ebc8ff80b700e600dc02081910ec62fac562801b01960f342d28cf900a102de06083af235e02da046c0df14f6286c04680cd0c5d02de06091ff00761d8c2a883af009a030c00d819100b6169405b8c0e818747fc1d78a3b14b229ec00d80f30c0e03d42008a0d14561a1c1eb80c5056e286a05bccf912d100ee01d91b10181016e0c880c28077016c01b80c107b201ac02691ff056e00ec0c8801b01ea002438e840f0d32135405b403b93fa00ec522405b81820f6402680cf01a6016c5548a2d0aa2062c077858f062a0adc57f405ba3fe036402d80c281b327ec3038a3481a703041ec82b70f62013403591ff01be033c15c82c701a6036406d85510192397a06dc1871aa90366290810913fe294c07780cd0316391a069c0c1075e01ac669804d23fe037c290810901a615440798e9a81a7148408485cd00660fbc0e181a51cd2044475240c38b1e030a067c0c10a420352060c04d0b5a01ac06087670ec6033c069827b17ad034e02680c10ece1d8c067806b01a603642d6827b00e5036606c80f50035036619b8ab907ee2d12069c04d01821d9c3b180cf0a4202168ad871d208a1d9c03585cd0036021485585a50a2e037c04787490e623a343628e8a819f01ac5178a65147e154400d80f514460fdc500878322b6072c526870d14be03cc1e384610f0a2642061c551015d030602685210b9a1f9c3b387630322299400d87830b9641141f284bf0b4a101205ec27707ee06fc07a824681730fdc5cd40298a0e405401440b78aa2163c2d687c10bb601cc4298fc50f9e02dc1e68508816f2a5c55b84b7150d023e04780b58192033452f40b388ea20a2057c0f30695026e5118a3f034a284a02ac05501590136026882104ea019a048c7631619020e3b18a92809b013405740518b1624b2026d2030ade02cc8e1821323fa031c8fc8fef04a201bc34392110dd20eec0a4890d093a01341cc83bd0ece34d405a805117322d6c0418bf480a302dc04883210136206407b87cf00a2) (ReplayFast.packedGroup 6 0x33145588af900ee306c04580e70e4a075428e8fe4809b01448d4827d182e06c45ac4017814a01442b78c41017e02940288c3d0a9a013419485f115ce2f7c2dc8017087a307c5568076814b02fc620804d0b3617c45ef80c9074a02d461e854d0b2620144b480af0f3a1e6c3cc86e900ee1f243c887e11002218c8ec90ed0e9a307c5b58687070e0d5c03680a50132039c5d58203164d02d6055804c816703cc1a8823081432b640c18a6080a301442cd80a10422280a050c051014202ae37f8c81089a35d417385e4814301442cd919114d217c45208a670142005c52d40a180a217c406f859b232246c44cd804080ef02fc0448ac900ee02842e1887b17fe09dc5c781f507760ee452781b1169d028605091f717e502860558bff23522e3c044827d014102ae5b28076814309dc564408fa312001203cccaf0585018e06f801c8093042400e40418212082c13e90df1c8d00fe06f810c807b166c002402f811e02d451f402d884a347c4444029831e00fa00dc2b10a3500362e082fc801316444964007800a0aec16384ed0012001c016801a800f001c0168008800f0aec0048029001a001c16285e509c205542cd83b900761d3c39a865304aa43cc345400d8052002434c84ed058a0aec2e180d7032a461c00988f1001a0424120801d03e643843454029801213b416282c7005a0a6c014402d8d4200ca014d1dd058e0aec16280090052001c276802d012a05142cd83b923b217c43a791910dd2037c30480f504b6194472c8cc11c6602cc2dc848909221d9467b8b32805b002434c80130e3a00ea014c6a11601006e00d86a113f60624517401b8306063c3508aaa801347ac00382bb058e1abc016857d0b5617042e28049003600bc02080091e161384022803901ce02f403180288013001c016857d0036010402482bb0d5e16ac2e085c5005e375411980091da2095403c400988b200f400482011e29010601685ab0b821714003857d003600bc02482bb0d5e0104785848b091a3c6412d8e34808300b42d585c10b8a001c2be801b005e01242bf82bb0d5e02ac71a80450072124c08483251e320cac12c402f89da0b1c0438041005d021e05b80871409006e26f801a805f0b1c27682bb014200bc0c78ad908fe0b1c56e87410b2a050c27683b90be2476464b808f0dd233dc56b402f805e02860c4818314c228bc0778ae2805f00bc5004087831e2b52020c04109a228140c48a5c80930aec3578007010e3bf2016c02d00920aec3578007010f382c0998f9a805b09cc02482bb0d5e0304043802d09c202fa016c02d0882028489380c31bfe04d471140c3826211247c040c185761abc02480c11c3a04cc7da40c180920aec35784e1017a02fe044827c817b028439b91d881430284711845f1f71021e70e81311f05012615d86af00720aec276800700921abc6ea80891e2204b4731808703fe0d8417f8d7f0a89012615d86af0089001e00385e4808b3c446ea81211d4100e67888ef3026e3752003c4df09c2001c00e80390ede45dc21485f50bee0122003c4df09c2407c055800709da011476584270852165c31985e1153a15ec08485190a2a0bcc1d889aa808b00e42a7908d021a0ccc54e84252066482a003c5c50bca02ac05484df09c222140bd817f203e0e3c05e83dd008a3b2c54e8006817b0e1437840b78312060c52e401d91ea007405b8113025a3a6a05bcdd1022e36ea059c69d0d422eca050c45b08ba38aa04fc69d0d422e82014cc17172e00a4569409d8726220a048c0911b1237ba048c21b08ba11447a7408d999202347ac84651eb5023622884531ec502264cd8004810f461c06f40638eca30e2019c03300b70f5c12f85c5200602a417e403380b600cc8c4839717721d945cd405b872e426c07390e3011646dc0199189176a16d46c98bad09a211fc044805b0aa6456c262870d016500ce0468063006646dc8c487651779018e019808d2312426c07388f112622e9c2ac81f70a3e2e4451b83510742063c315403389ce023401980910a9a021c3b284e123122eac20b833900c5021e0468765011a139c2da8033012213440438143031e0e2c6858d48810f4624031c329147500ce04692012136039c871808b07ca16d48c484cd09c21534019847f00c610c4822869912f6209c3cc838b072228c2019c4df0a9a1384266909b01ce438c045852109ea46242e2814b1746021c0198063107a210423e87990ef20e2c0508a330d32167405f840b096102468c4809112be2eca048c765011b46242e2809107ba48540be8885173a039c045854d03ee2e8435787410d3a02344af8b98811b139c2da859109a211fc4bd8063104e10c404687f4812317c48c4809123d62e82048d189171a2dfc02991b7173902365cb84e11b1502268c485c511e2461c5d24087a31210c45d7405b88622ed202bc5f10ade038200bc54d0121004600889f91336016a008c05b236e0044515805b002e288c51380ef230623c45078a250aa6017c3338057102e016c4788a250bca133423340578fd2015c50f84ef2362288202bd183141e0ea41b583b3161e288450e870f0111004600b8a23002202345134017802e1d94515401780b6170c45080871442289c9068a1d00ae005c2f88a1e802f03b40c480170a1a1ffc2b48d1a81230d5c0668694811b016c04391ab1445))) (q (q (ReplayFast.packedGroup 6 0x164c0e68c9d125900865e883591631007e024802f01be007c2a6809f0d5e3a3a00fc0230092001c06380b916b9005600d8011009200bc06f80190ea60004011801f00420afc1b38e850a9a01fc35780148043000400c83d10022006c002859b01de16e4024800719d200942a6802117a1009601780df11aa39bc0c1809a804300142cd800719d2006c0088049005e000400c83d10ea603bc2dc8023018e2c645ae88d5034a024405f84e11bbd007e07785210212393c2a688c317a20d945fb4019800a166c8ea80010b72006c0088019000a01240038b6314ca060c00f82bf163e17445b28c26803f060c003804917420fdc5b140198092001c0028a3f168a2f5c0c183a703ee03645e08bd1208642a440240118036000400380050542062429580110f4a007c3cc835106ae1d9401080191695008600281f701b228f44028bc480330d5c1a3859b149613ac40282a917d62f9405b84a4800300040358019003700145368fee803314840118005003228340fb80d9021227fc03980df019203cc2a68e4e8033012401180b2800301ac0a885210046012400280db00e6037c064854d0002006456e81f70212059c72740198092008c55c8007153600140a880730e82006402e8b65010d00660248023157201cc0298ac70b6e001c54d83a702a203240378687000a164c2a681430a5a25a43cb879d0dd21f248eb838500322a2400d81a506b2009200cc741004601240038a9b05420afc1b38aab079e089434f80bc8003008c06d807302a2032400283a100a2000455b876503ee2b12000c0050b260e2c3cd8833242e1ba48eb83870f221e7443787c90a9a139c19c83a100a2063c03786870b36008c00382a106ae10ec036813f06fa0dec1e083c501d603c401380a3032e006403a824300e20084000877f00c2029436b869920fe2a4c15f809280eb2a9454a8a83012e2a6200cc593054210ec1e2835707161e6c3f0879d0f92063c1d08023000e001400c809909c2430c552406f8b2605440118049000e00142cd90ed0e9e1ba41cd921710721e841c5880502b62a6c0378075116a021a06dc04b015702ac00240d9a33a001205bc691084202dc38384a30c71035e00b8ecb01a103567cd8f910116382a069cb7b14fe31340c2821681a303440698089011a3882069ce1500ee3ea2068ce291f6e022c7d740cf819e3884704809d1c51033e0678f9900ee3e7a067c0a500123eda066c0cd1c2a388403c8e08819b03347cc808b1f1d033600480831f5102a60628f9e80470014003804709be02a4868817f019617140a5859b192e1d3c3a68b090dea008c28840cba36e0012008c3a1073e0042064c073019603344fe40c780e6060c0c48a5e818b027403c8fae818737bc0418f508183022c03c8de8815f02bc040809d1eb102fe01780df0d961afc3678e731cea2204738406980d2128424240959bb23c940998ec680b713840024049809200141d68a6d22d9012602d800511e202ac03591b72362037c024403f8a6e403a00cc03f003204fa039c0bf15ae025403991b11599025605f80c080e702fc56b91a901861abc04a8aaf00e6166c578802d153e01ac55f8a8d19d225240d28d28817f02fc061d1eb00e503068c18ad6817f1d9457840bd910e1f3c63587f0816f1a4431a8748816b2d9400240b38eca2802057cf5101123d3a030c44100c1002622e8008814b117c004409d88b60022048c553001102362298008811711440044089889e0022041c44900110206223800880f31114004407788ca0022028c18f0165006e1d1801a808b0144022405b80b60012019c033000901ae2f88004801f31443b28c288007003c001406780120244819808c80bf0a9c1598b9c807f1564004402d8772325c016800509da17c401f402d800a47641dc8c97007a001402384e10772137c01684ed00ae17040048737010210e48b58c050039015e8f4800480a30144099811d1b81014676081191c45013678586c11dc5012e4788004808f17940024041822a048c08f8db48077149c00440398862002200cc05f0011005e0408008801b105c004c0170072019c00491eb183d00263a08017007200240288143008e01dc0068c1b0b6e1c3c044827d15a6115c07b83730f4a1e9c3bb80411832164c27380190fe9003600b8039001a0224569400d808205ac01c80171832019c004800d09be00ea023c039002e0224569827d00ce00242f880410a261e5c7e28af901ce180c0268c1b09be1c9c04e4041802e00e40558066807302fc002899b000a002401c83af0b3647fc06f91af2322010201cc36b061246a435781550071002602388210011011e00b806716ca0026004804b002e019c041806b04fa015c13b804680af005c0d480668013022475891f909da484431686970cfe1ba48fe80c724420eec13e859d002e15bc8c8805700f205345698c171832306c1de800880f309f41d69195155a1abc0aa810921be3a8200bc01723d6001200bc0050eca46dc00b404d933609f402885f1007630645ed8c3510c6165403c403b80a2166c2c9803b009a022c5698b9704a6486a045c27d0b26218c03cc6e900f246c403b404d84fa17c45ec8abb04ee2e0201dc5f1007646a45e6403b80a2164c13e859b18c61e5c3cd8fc5106601348ec81eb077200ec3dc919309021ba45698c1f00f2) (ReplayFast.packedGroup 5 0x33200cc6c10023010406a80790089001e36880ae800744cc02d8027228a000400c885f0bee01a42fa80350036035c364805b004e44cc0008019228a217c2fb8069014e00947098dd31c3e31e40488129023a36dc6df850f017600a40198109020e001c008879f000500960128d8f1c8a3e9c78781251d16143c260802f1fce3ee2012c08b02663c1200cc0192289006e018801b1a9a37c47b1808b004a3d6a00dc031082a006c6f78c6d011237ac012d00f08d6016401982852121006e0188077011a352c00d8f5900660a1401f401180720042004c0251ea63d8c0048df0808b020c71140419f5603540048e1680330104235401381a201ec36486b71f62022c715400f801e1ad4009400b8d9a0062002c00b0009001e0038004806f00dc0024043a1da0012020ca9d000900ce2e080048063165c002402f8b860012014c5c50009009e26f8004804b00947a880a51bdd009603b809d1bd1008e0168b08802f11dc00b40218cb2007e807800100a90036006801f01823d3a00fc00d018200246f5401b9ea211ac7ac40198032031405480891f1d00667cc8fb701023ea200acfbb1f6601e47d140139eaa3d7403c8f64801f3d7c7ab80791ecd00360618f588017004c01b864a800f2d94003859d21b6000443183ff0426010c02584370e6e005a003cfef1d62001c6188b651846167413c8001001a029c34e84d100163434042804c801b000405891fd23f2001c2ce827916be00045b28c23001a2b641bc8b9d09c2078c00782b116363ac4618869d1612404414c81d120ea0112007c4e116ca000490886ff00cd00365b280071846167413c8b5f0d123ac46188001011e00cc02f869f1fde01f4032800d02fe43440b280bb01621abc44e84e11ee237d47af8ecb01063d5a006cfef014e41aa003c7650bca137c2708eb10b3a09e40008b7b189a0acc344856f06ea31440068f55161210dc0334001801e036401180010196006c1508015000e00c400c83df003e02d4069401f8eca005200cc0150002032c1ab806b07e9005600d80010196012453080230022001c5af80b50362308a007c0cb0002008c0248007000a006c008800f15b22d7c6148a610bce1e5c7e2801503ee197c5fc40158002003c0658049000e008c00d8b5f1852004453085e70f2e3f1456c8c3115f2039c0358062801f00148f580010196012400780cb00460004018801b00920044150806b01be0f7c23d838b00521e5c1ab80411f8a2be45f74011814206240c78a08800301ac002800111e202aa000c01b0022012401780df000200641e88753000a166c0038015068e007c15f8ce900421534737809b0306)) (q (ReplayFast.packedGroup 4 0x3401380030046002402d8005084a0062001c0030002016c0138005084a003c36686c10029000e00380030002445c05640078002001c00b800b0022007c00e8f688017005c02d8027000a1094000800b0075007e00e86c11f7d005e02d8027000a10940008023002e002401d4017804e008c00480050026001c02d8027084a1b047d880211f41001e02d8027000a109400080070d0e007c009c027005a42c2003c05b0002004c00880068027000400e80010da21ae47b84005800200147f38017003a016c009801f8da21ae47b882391eae02946fa4013800200147f38017003a004c2fa805b003e3efc11c8fa100123ec4010c0791f71007e2fa86130d823dbc7b486430eaa18c431680951eda065c36c869b0756148401c84371eb5007635a86cd0d8a3daa00bc6250c4e010a009c05b005600147f38027000200740098239002d00762fa8008800b17dc2fa802f003a00143af8385007a013a009c01300cd0076008801d0c9600dc0158016803b192c047802700b61dbc002830d00390046001805b00410026001805b003d000e02d80010006015c01780330012359c00680250d9a1b0406690110021009602d8057000600cc0048d670002003432780188013015c0198003004e016c0008009002e10dc01186cd019d006e000800d0d9a) (ReplayFast.packedGroup 1 0x470002016c05540018002004402d80050026009c212801a8003009c00180230012016c00284250002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28911 : (runProg 6 (evenMask 217) (s28911,get4 s28911 0) p28911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 54] [12] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h12 h39 h56 h64 h68 h72 h80 h103 h108 h120 h124 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u76 := (R u12 Z565 12)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28911 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1005,Z5062,Z1005,Z1005⟩,⟨(R (R Z1658 u80 80) u128 128),Z5666,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2512 113),(R Z6839 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3866,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1172,Z5186,Z1172,Z1172⟩,⟨(R u45 Z1879 45),(R Z6022 u68 68),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2719 113),Z7234,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z556,Z4235,Z556,Z556⟩,⟨Z1353,Z5329,Z1353,Z1353⟩,⟨Z2156,(R Z6310 u80 80),Z2156,Z2156⟩,⟨(R u126 (R u124 Z2985 124) 126),(R Z7451 u80 80),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨Z776,Z4472,Z776,Z776⟩,⟨(R u29 Z1477 29),Z5511,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),Z6590,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3352,Z7701,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3677,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1041 u68 68),Z5090,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1755,Z5718,Z1755,Z1755⟩,⟨(R u49 Z2531 49),(R (R Z6864 u68 68) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z343,Z4132,Z343,Z343⟩,⟨Z1201,Z5216,Z1201,Z1201⟩,⟨Z1954,Z6102,Z1954,Z1954⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7303 u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u12 Z574 12),Z4310,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1385,Z5375,Z1385,Z1385⟩,⟨Z2189,Z6366,Z2189,Z2189⟩,⟨(R u124 Z3032 124),(R Z7486 u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4526,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1503 29),Z5541,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6674,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3458,Z7755,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3721,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1118,Z5117,Z1118,Z1118⟩,⟨Z1818,Z5778,Z1818,Z1818⟩,⟨(R u49 Z2579 49),(R (R Z7075 u80 80) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4164,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u72 Z1235 72),Z5241,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u39 Z1996 39),(R Z6175 u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z7379 u108 108),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z618,Z4352,Z618,Z618⟩,⟨Z1410,Z5430,Z1410,Z1410⟩,⟨(R Z2238 u108 108),Z6442,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7571 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z936,Z4568,Z936,Z936⟩,⟨(R u29 Z1555 29),Z5587,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2409 109),(R Z6775 u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3506⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3793,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1142,Z5142,Z1142,Z1142⟩,⟨Z1836,(R Z5958 u68 68),Z1836,Z1836⟩,⟨(R u113 Z2617 113),(R Z7196 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z509 u76 76),Z4204,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1316,Z5270,Z1316,Z1316⟩,⟨(R u72 Z2074 72),Z6242,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u113 Z2928 113),(R Z7421 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z718 u80 80),Z4426,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u124 Z1443 124),Z5459,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2299 45),Z6518,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3263 u125 125),Z7661,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z989,Z4670,Z989,Z989⟩,⟨(R u93 Z1593 93),Z5618,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R Z6799 u68 68) u108 108),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1017,Z5067,Z1017,Z1017⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5675,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),(R Z6843 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z298,Z3881,Z298,Z298⟩,⟨Z1180,Z5197,Z1180,Z1180⟩,⟨Z1931,(R Z6042 u80 80),Z1931,Z1931⟩,⟨(R u56 Z2750 56),Z7268,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z561 u76 76),Z4252,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1357,Z5345,Z1357,Z1357⟩,⟨Z2160,(R Z6318 u80 80),Z2160,Z2160⟩,⟨(R u126 Z2990 126),(R (R Z7461 u80 80) u108 108),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u12 Z783 12),Z4490,(R u12 Z783 12),(R u12 Z783 12)⟩,⟨(R u93 Z1486 93),Z5516,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,Z6610,Z2329,Z2329⟩,⟨Z3382,Z7733,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3683,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),Z5097,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1761,Z5732,Z1761,Z1761⟩,⟨(R u113 Z2551 113),(R Z6869 u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z389 72),Z4140,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1206,Z5223,Z1206,Z1206⟩,⟨Z1963,Z6122,Z1963,Z1963⟩,⟨(R (R Z2834 u103 103) u120 120),Z7316,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u12 Z578 12),Z4326,(R u12 Z578 12),(R u12 Z578 12)⟩,⟨Z1391,Z5384,Z1391,Z1391⟩,⟨Z2203,Z6385,Z2203,Z2203⟩,⟨Z3037,Z7512,Z3037,Z3037⟩⟩,⟨⟨Z906,Z4531,Z906,Z906⟩,⟨(R u93 Z1527 93),Z5546,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z6721 u68 68),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,⟨Z3464,(R Z7777 u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1122,Z5122,Z1122,Z1122⟩,⟨Z1822,Z5801,Z1822,Z1822⟩,⟨(R u49 Z2589 49),Z7174,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u12 Z471 12),Z4170,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u72 Z1244 72),Z5248,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u39 Z2002 39),Z6190,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u56 Z2853 56),(R Z7400 u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4381,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1414,Z5438,Z1414,Z1414⟩,⟨Z2243,Z6462,Z2243,Z2243⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),Z7606,(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨Z957,Z4595,Z957,Z957⟩,⟨(R u29 Z1565 29),Z5593,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2421 109),(R (R Z6782 u68 68) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3808,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1146,Z5151,Z1146,Z1146⟩,⟨Z1845,(R Z5974 u68 68),Z1845,Z1845⟩,⟨(R Z2652 u60 60),Z7202,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u12 Z513 12),Z4211,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1328,Z5279,Z1328,Z1328⟩,⟨(R u109 Z2110 109),Z6258,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2946,(R Z7429 u80 80),Z2946,Z2946⟩⟩,⟨⟨Z722,Z4442,Z722,Z722⟩,⟨Z1450,Z5468,Z1450,Z1450⟩,⟨(R u45 Z2304 45),(R Z6541 u108 108),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3317,Z7673,Z3317,Z3317⟩⟩,⟨⟨Z993,Z4675,Z993,Z993⟩,⟨(R u64 Z1613 64),Z5633,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u49 Z2490 49),(R Z6819 u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1024,Z5075,Z1024,Z1024⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5693,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z6849 u68 68) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3885,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1190,Z5203,Z1190,Z1190⟩,⟨Z1942,Z6058,Z1942,Z1942⟩,⟨(R u126 Z2777 126),Z7279,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u12 Z566 12),Z4268,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1368,Z5354,Z1368,Z1368⟩,⟨Z2180,(R Z6330 u80 80),Z2180,Z2180⟩,⟨(R Z3020 u60 60),(R (R Z7470 u80 80) u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u12 Z790 12),Z4496,(R u12 Z790 12),(R u12 Z790 12)⟩,⟨(R u93 Z1491 93),Z5526,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),(R Z6634 u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3434,Z7737,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1091,Z5105,Z1091,Z1091⟩,⟨(R u39 Z1770 39),Z5742,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2555 113),(R Z6878 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R u72 (R Z404 u68 68) 72) u80 80),Z4147,(R (R u72 (R Z404 u68 68) 72) u80 80),(R (R u72 (R Z404 u68 68) 72) u80 80)⟩,⟨(R u56 Z1214 56),Z5229,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1974,Z6138,Z1974,Z1974⟩,⟨(R (R Z2838 u103 103) u120 120),Z7345,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u12 Z582 12),Z4332,(R u12 Z582 12),(R u12 Z582 12)⟩,⟨Z1395,Z5398,Z1395,Z1395⟩,⟨Z2212,Z6406,Z2212,Z2212⟩,⟨(R u124 Z3080 124),Z7519,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z926,Z4536,Z926,Z926⟩,⟨(R u93 Z1531 93),Z5554,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2385 45),(R Z6752 u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3489,Z7783,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1131,Z5129,Z1131,Z1131⟩,⟨Z1827,Z5842,Z1827,Z1827⟩,⟨(R u113 Z2603 113),(R Z7188 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z491,Z4187,Z491,Z491⟩,⟨(R u93 Z1281 93),Z5257,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z6206 u108 108),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z7407 u80 80),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z671,Z4388,Z671,Z671⟩,⟨(R u12 Z1419 12),Z5447,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u12 Z2249 12),Z6478,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R Z7645 u108 108),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨Z968,Z4604,Z968,Z968⟩,⟨(R u29 Z1569 29),Z5601,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u64 Z2451 64),(R (R (R Z6786 u68 68) u80 80) u108 108),(R u64 Z2451 64),(R u64 Z2451 64)⟩,Z3538⟩⟩,⟨⟨⟨Z255,Z3830,Z255,Z255⟩,⟨Z1154,Z5159,Z1154,Z1154⟩,⟨(R Z1865 u108 108),(R Z5990 u68 68),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u124 Z2669 124),Z7209,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u12 Z521 12),Z4216,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1335,Z5297,Z1335,Z1335⟩,⟨(R u109 Z2122 109),Z6278,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2970 u60 60),(R Z7438 u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z746,Z4448,Z746,Z746⟩,⟨(R Z1460 u76 76),Z5480,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2312 45),Z6554,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3325,Z7678,Z3325,Z3325⟩⟩,⟨⟨Z997,Z4706,Z997,Z997⟩,⟨(R u64 Z1626 64),Z5646,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u49 Z2499 49),(R Z6823 u68 68),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3671,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1033,Z5083,Z1033,Z1033⟩,⟨Z1735,Z5710,Z1735,Z1735⟩,⟨(R u49 Z2526 49),(R Z6853 u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z331 72),Z4123,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1197,Z5210,Z1197,Z1197⟩,⟨Z1947,(R Z6074 u108 108),Z1947,Z1947⟩,⟨Z2787,(R Z7298 u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u12 Z570 12),Z4292,(R u12 Z570 12),(R u12 Z570 12)⟩,⟨Z1380,Z5366,Z1380,Z1380⟩,⟨(R Z2185 u108 108),Z6350,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3028 124),(R Z7479 u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4515,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5533,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2357 109),Z6654,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3452,(R Z7749 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,Z5110,Z1108,Z1108⟩,⟨(R Z1813 u103 103),Z5760,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2574,Z6954,Z2574,Z2574⟩⟩,⟨⟨Z429,Z4152,Z429,Z429⟩,⟨Z1229,Z5236,Z1229,Z1229⟩,⟨(R u39 Z1987 39),Z6154,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z7363 u108 108),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u12 Z586 12),Z4346,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1406,Z5411,Z1406,Z1406⟩,⟨Z2232,(R Z6422 u108 108),Z2232,Z2232⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),(R Z7539 u108 108),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨Z931,Z4555,Z931,Z931⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5571,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2395 45),(R Z6760 u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3496,(R Z7819 u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1136,Z5137,Z1136,Z1136⟩,⟨Z1831,Z5915,Z1831,Z1831⟩,⟨(R u113 Z2613 113),(R Z7192 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z504,Z4194,Z504,Z504⟩,⟨(R u93 Z1293 93),Z5262,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2044 56),Z6218,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u49 Z2895 49),(R Z7415 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z695,Z4404,Z695,Z695⟩,⟨(R u12 Z1427 12),Z5454,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u12 Z2257 12),Z6498,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7653 u108 108),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z984,Z4652,Z984,Z984⟩,⟨(R u93 Z1583 93),Z5608,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u64 Z2455 64),(R Z6794 u68 68),(R u64 Z2455 64),(R u64 Z2455 64)⟩,Z3543⟩⟩,⟨⟨⟨(R u72 Z276 72),Z3854,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1165,Z5173,Z1165,Z1165⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z6006 u68 68),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2705,Z7223,Z2705,Z2705⟩⟩,⟨⟨Z550,Z4230,Z550,Z550⟩,⟨Z1344,Z5313,Z1344,Z1344⟩,⟨Z2144,(R Z6298 u80 80),Z2144,Z2144⟩,⟨(R u126 Z2978 126),(R Z7445 u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z771 u80 80),Z4467,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1472 29),Z5494,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2317 109),(R Z6574 u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3335,(R Z7690 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z1001,Z5058,Z1001,Z1001⟩,⟨(R Z1654 u128 128),Z5657,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2508 113),(R Z6830 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1006,Z5063,Z1006,Z1006⟩,⟨Z1659,Z5667,Z1659,Z1659⟩,⟨(R u113 Z2513 113),(R Z6840 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3868,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1175,Z5193,Z1175,Z1175⟩,⟨(R u109 Z1905 109),Z6030,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2720 113),Z7235,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z557,Z4236,Z557,Z557⟩,⟨Z1354,Z5330,Z1354,Z1354⟩,⟨Z2157,(R Z6311 u80 80),Z2157,Z2157⟩,⟨(R u124 Z2987 124),(R (R Z7454 u80 80) u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u12 Z778 12),Z4486,(R u12 Z778 12),(R u12 Z778 12)⟩,⟨(R u29 Z1483 29),Z5512,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2324 109),Z6594,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3353,Z7708,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3679,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1042,Z5091,Z1042,Z1042⟩,⟨Z1756,Z5719,Z1756,Z1756⟩,⟨(R u49 Z2532 49),(R (R Z6865 u68 68) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4136,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1202,Z5217,Z1202,Z1202⟩,⟨Z1960,Z6106,Z1960,Z1960⟩,⟨(R u39 Z2807 39),(R Z7305 u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u12 Z575 12),Z4311,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1388,Z5376,Z1388,Z1388⟩,⟨Z2197,(R Z6374 u108 108),Z2197,Z2197⟩,⟨(R u124 Z3033 124),(R Z7494 u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z883,Z4527,Z883,Z883⟩,⟨(R u29 Z1505 29),Z5542,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2362 109),Z6690,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3460,Z7759,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3722,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1119,Z5118,Z1119,Z1119⟩,⟨Z1819,Z5782,Z1819,Z1819⟩,⟨(R u49 Z2586 49),(R Z7080 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4166,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1238,Z5242,Z1238,Z1238⟩,⟨(R u39 Z1998 39),Z6178,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u56 Z2850 56),Z7392,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4367,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1411,Z5431,Z1411,Z1411⟩,⟨(R Z2239 u108 108),Z6450,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7574,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z941,Z4572,Z941,Z941⟩,⟨(R u29 Z1556 29),Z5589,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2411 109),(R (R Z6779 u68 68) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3794,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1143,Z5143,Z1143,Z1143⟩,⟨Z1837,(R Z5962 u68 68),Z1837,Z1837⟩,⟨Z2626,(R Z7198 u80 80),Z2626,Z2626⟩⟩,⟨⟨Z510,Z4207,Z510,Z510⟩,⟨Z1321,Z5271,Z1321,Z1321⟩,⟨(R (R Z2077 u103 103) u120 120),Z6246,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u113 Z2933 113),(R Z7426 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z719 u80 80),Z4427,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1444,Z5463,Z1444,Z1444⟩,⟨(R u45 Z2300 45),Z6526,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 (R u56 Z3272 56) 64),(R Z7667 u108 108),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨Z990,Z4671,Z990,Z990⟩,⟨(R u93 Z1594 93),Z5620,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6801 u68 68),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1019,Z5068,Z1019,Z1019⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5679,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6844 u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z300,Z3882,Z300,Z300⟩,⟨Z1181,Z5198,Z1181,Z1181⟩,⟨Z1936,Z6046,Z1936,Z1936⟩,⟨(R Z2759 u62 62),(R Z7272 u108 108),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z562 u76 76),Z4254,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1358,Z5347,Z1358,Z1358⟩,⟨Z2161,(R Z6319 u80 80),Z2161,Z2161⟩,⟨(R u126 Z2991 126),(R Z7464 u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R u12 Z784 12),Z4492,(R u12 Z784 12),(R u12 Z784 12)⟩,⟨(R u93 Z1487 93),Z5520,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),Z6613,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3405,(R Z7734 u108 108),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3684,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),Z5101,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1762,Z5733,Z1762,Z1762⟩,⟨(R u113 Z2552 113),(R Z6870 u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z395 72),Z4143,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u56 Z1208 56),Z5224,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1966,Z6126,Z1966,Z1966⟩,⟨(R Z2835 u120 120),Z7328,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u12 Z579 12),Z4327,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1392,Z5385,Z1392,Z1392⟩,⟨Z2209,Z6386,Z2209,Z2209⟩,⟨Z3038,(R Z7515 u108 108),Z3038,Z3038⟩⟩,⟨⟨Z907,Z4532,Z907,Z907⟩,⟨(R u93 Z1528 93),Z5550,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2382,(R (R Z6724 u68 68) u108 108),Z2382,Z2382⟩,⟨Z3465,(R Z7778 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3737,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1124,Z5126,Z1124,Z1124⟩,⟨Z1823,Z5802,Z1823,Z1823⟩,⟨(R u49 Z2590 49),Z7175,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u12 Z472 12),Z4171,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R Z1249 u120 120),Z5249,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u39 Z2003 39),Z6194,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z7403 u80 80),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4382,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1415,Z5442,Z1415,Z1415⟩,⟨Z2244,(R Z6466 u108 108),Z2244,Z2244⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),(R Z7612 u108 108),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩,⟨⟨Z959,Z4599,Z959,Z959⟩,⟨(R u29 Z1566 29),Z5597,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2424 109),(R (R Z6783 u68 68) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3813,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1147,Z5152,Z1147,Z1147⟩,⟨Z1847,(R Z5978 u68 68),Z1847,Z1847⟩,⟨(R u124 Z2662 124),Z7203,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u12 Z516 12),Z4212,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1329,Z5280,Z1329,Z1329⟩,⟨(R u109 Z2115 109),Z6262,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2967 u60 60) u62 62),(R Z7430 u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z724,Z4443,Z724,Z724⟩,⟨(R u124 Z1452 124),Z5472,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2306 45),(R Z6542 u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3318,Z7674,Z3318,Z3318⟩⟩,⟨⟨Z994,Z4676,Z994,Z994⟩,⟨(R u64 Z1616 64),Z5637,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u49 Z2492 49),(R Z6820 u68 68),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3649,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1026,Z5077,Z1026,Z1026⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5697,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,(R Z6850 u68 68),Z2522,Z2522⟩⟩,⟨⟨(R Z321 u8 8),Z3886,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1193,Z5207,Z1193,Z1193⟩,⟨Z1943,Z6062,Z1943,Z1943⟩,⟨(R u126 Z2778 126),(R Z7293 u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u12 Z567 12),Z4276,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1369,Z5357,Z1369,Z1369⟩,⟨Z2182,(R Z6334 u80 80),Z2182,Z2182⟩,⟨(R Z3023 u60 60),(R (R Z7472 u80 80) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z793,Z4510,Z793,Z793⟩,⟨(R u93 Z1493 93),Z5527,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2336 45),(R Z6638 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3437,(R Z7741 u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,Z5106,Z1095,Z1095⟩,⟨Z1789,Z5746,Z1789,Z1789⟩,⟨(R u113 Z2556 113),(R Z6902 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R u72 (R Z405 u68 68) 72) u80 80),Z4148,(R (R u72 (R Z405 u68 68) 72) u80 80),(R (R u72 (R Z405 u68 68) 72) u80 80)⟩,⟨(R u56 Z1216 56),Z5230,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1975,(R Z6142 u108 108),Z1975,Z1975⟩,⟨(R u56 Z2841 56),Z7349,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u12 Z583 12),Z4334,(R u12 Z583 12),(R u12 Z583 12)⟩,⟨Z1396,Z5402,Z1396,Z1396⟩,⟨Z2214,Z6410,Z2214,Z2214⟩,⟨(R u124 Z3082 124),(R Z7524 u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z927,Z4550,Z927,Z927⟩,⟨(R u93 Z1532 93),Z5558,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2386 45),(R Z6753 u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3491,Z7787,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1132,Z5131,Z1132,Z1132⟩,⟨Z1828,Z5846,Z1828,Z1828⟩,⟨(R u113 Z2604 113),(R Z7189 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z492,Z4188,Z492,Z492⟩,⟨(R u93 Z1286 93),Z5258,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6210,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u56 Z2859 56),(R Z7409 u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z692,Z4395,Z692,Z692⟩,⟨(R u12 Z1421 12),Z5448,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u12 Z2251 12),Z6482,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3211,Z7646,Z3211,Z3211⟩⟩,⟨⟨Z979,Z4619,Z979,Z979⟩,⟨(R u93 Z1580 93),Z5602,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u64 Z2452 64),(R (R Z6787 u68 68) u80 80),(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3539⟩⟩,⟨⟨⟨Z264,Z3847,Z264,Z264⟩,⟨Z1155,Z5160,Z1155,Z1155⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5994 u68 68),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u124 Z2674 124),Z7210,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u12 Z522 12),Z4219,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1341,Z5298,Z1341,Z1341⟩,⟨Z2133,Z6282,Z2133,Z2133⟩,⟨(R (R Z2972 u60 60) u62 62),(R Z7440 u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z747,Z4450,Z747,Z747⟩,⟨(R u29 Z1468 29),Z5488,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),Z6558,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3326,Z7682,Z3326,Z3326⟩⟩,⟨⟨Z998,Z4707,Z998,Z998⟩,⟨Z1627,Z5653,Z1627,Z1627⟩,⟨(R u49 Z2505 49),(R Z6824 u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3672,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1036 u68 68),Z5087,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1736,Z5711,Z1736,Z1736⟩,⟨(R u49 Z2528 49),(R (R Z6856 u68 68) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z332 72),Z4124,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1198,Z5211,Z1198,Z1198⟩,⟨Z1948,Z6078,Z1948,Z1948⟩,⟨(R u56 (R u39 Z2790 39) 56),(R (R Z7300 u80 80) u108 108),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u12 Z571 12),Z4294,(R u12 Z571 12),(R u12 Z571 12)⟩,⟨Z1381,Z5367,Z1381,Z1381⟩,⟨(R Z2186 u108 108),Z6354,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3029 124),(R Z7481 u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4516,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1500,Z5535,Z1500,Z1500⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6658,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3454,(R Z7750 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1111,Z5114,Z1111,Z1111⟩,⟨(R Z1814 u103 103),Z5769,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2575,Z6996,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z434 65),Z4155,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u72 Z1230 72),Z5237,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u39 Z1989 39),Z6158,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u56 Z2846 56),(R Z7370 u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u12 Z588 12),Z4347,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨Z1407,Z5419,Z1407,Z1407⟩,⟨Z2235,Z6426,Z2235,Z2235⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z7546 u108 108),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z932,Z4562,Z932,Z932⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5572,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6764 u68 68) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3498,(R Z7823 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1137,Z5138,Z1137,Z1137⟩,⟨Z1832,Z5923,Z1832,Z1832⟩,⟨(R u113 Z2614 113),(R Z7193 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z506 u76 76),Z4196,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1304,Z5263,Z1304,Z1304⟩,⟨(R u56 Z2047 56),(R Z6234 u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u49 Z2907 49),(R (R Z7416 u80 80) u108 108),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z696,Z4418,Z696,Z696⟩,⟨(R u12 Z1430 12),Z5455,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u12 Z2260 12),Z6502,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7654,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z985,Z4654,Z985,Z985⟩,⟨(R u93 Z1590 93),Z5610,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2457,(R Z6796 u68 68),Z2457,Z2457⟩,Z3547⟩⟩,⟨⟨⟨(R u72 Z277 72),Z3855,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1167,Z5177,Z1167,Z1167⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z6010 u68 68),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u113 Z2708 113),Z7228,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z551,Z4231,Z551,Z551⟩,⟨Z1347,Z5318,Z1347,Z1347⟩,⟨Z2150,(R Z6302 u80 80),Z2150,Z2150⟩,⟨(R u126 Z2979 126),(R (R Z7446 u80 80) u108 108),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R Z772 u80 80),Z4468,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1473 29),Z5498,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),Z6578,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3337,Z7692,Z3337,Z3337⟩⟩,⟨⟨Z1002,Z5059,Z1002,Z1002⟩,⟨(R (R Z1655 u80 80) u128 128),Z5658,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2509 113),(R (R Z6832 u68 68) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1008,Z5064,Z1008,Z1008⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5671,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),(R (R Z6841 u68 68) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3875,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1177,Z5194,Z1177,Z1177⟩,⟨(R Z1920 u103 103),Z6034,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2731 u125 125),(R Z7241 u108 108),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z559 u76 76),Z4250,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1355,Z5335,Z1355,Z1355⟩,⟨Z2158,(R Z6314 u80 80),Z2158,Z2158⟩,⟨(R u124 Z2988 124),(R Z7455 u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z780,Z4487,Z780,Z780⟩,⟨(R u93 Z1484 93),Z5514,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),(R Z6602 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3357,(R Z7713 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3680,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1044 29),Z5092,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1759,Z5720,Z1759,Z1759⟩,⟨(R u113 Z2549 113),(R (R Z6866 u68 68) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 Z382 72),Z4138,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1203,Z5221,Z1203,Z1203⟩,⟨Z1961,Z6114,Z1961,Z1961⟩,⟨Z2828,Z7307,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z576 12),Z4314,(R u12 Z576 12),(R u12 Z576 12)⟩,⟨Z1389,Z5377,Z1389,Z1389⟩,⟨Z2198,Z6378,Z2198,Z2198⟩,⟨(R u124 Z3034 124),(R Z7505 u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z894,Z4528,Z894,Z894⟩,⟨(R u29 Z1506 29),Z5544,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6694,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3462,(R Z7769 u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3724,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1120,Z5120,Z1120,Z1120⟩,⟨Z1820,Z5796,Z1820,Z1820⟩,⟨(R u49 Z2587 49),(R Z7152 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z455,Z4167,Z455,Z455⟩,⟨(R u72 Z1239 72),Z5246,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u39 Z1999 39),Z6182,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u64 (R u56 Z2851 56) 64),(R Z7398 u80 80),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4378,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1412,Z5432,Z1412,Z1412⟩,⟨(R Z2240 u108 108),Z6454,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7584,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z953,Z4587,Z953,Z953⟩,⟨(R u29 Z1557 29),Z5591,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2412 109),(R (R Z6780 u68 68) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3797,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1144,Z5147,Z1144,Z1144⟩,⟨Z1838,(R Z5966 u68 68),Z1838,Z1838⟩,⟨Z2628,(R Z7199 u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z511 u76 76),Z4208,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1322,Z5272,Z1322,Z1322⟩,⟨Z2083,Z6250,Z2083,Z2083⟩,⟨(R u113 Z2934 113),(R (R Z7427 u80 80) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z720 u80 80),Z4428,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u124 Z1446 124),Z5464,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2302 45),Z6534,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 (R u56 Z3273 56) 64),(R Z7668 u108 108),(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩,⟨⟨Z991,Z4672,Z991,Z991⟩,⟨(R u93 Z1595 93),Z5624,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),(R Z6802 u68 68),(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1020,Z5072,Z1020,Z1020⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5687,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6845 u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u39 Z316 39),Z3883,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1184,Z5201,Z1184,Z1184⟩,⟨Z1937,Z6050,Z1937,Z1937⟩,⟨(R u126 Z2768 126),(R Z7273 u108 108),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z563 u76 76),Z4257,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1359,Z5351,Z1359,Z1359⟩,⟨Z2162,(R (R Z6322 u80 80) u108 108),Z2162,Z2162⟩,⟨Z2999,(R Z7466 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z787,Z4494,Z787,Z787⟩,⟨(R u93 Z1489 93),Z5521,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),Z6614,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3432,Z7735,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3688,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),Z5103,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1763,Z5737,Z1763,Z1763⟩,⟨(R u113 Z2553 113),(R Z6875 u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R u72 (R Z400 u68 68) 72) u80 80),Z4144,(R (R u72 (R Z400 u68 68) 72) u80 80),(R (R u72 (R Z400 u68 68) 72) u80 80)⟩,⟨(R u56 Z1210 56),Z5225,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1969,Z6130,Z1969,Z1969⟩,⟨(R (R Z2836 u103 103) u120 120),Z7338,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u12 Z580 12),Z4328,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1393,Z5389,Z1393,Z1393⟩,⟨Z2210,Z6390,Z2210,Z2210⟩,⟨Z3043,Z7517,Z3043,Z3043⟩⟩,⟨⟨Z920,Z4534,Z920,Z920⟩,⟨(R u93 Z1529 93),Z5552,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2383 45),(R Z6748 u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3467,(R Z7779 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3738,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1125,Z5127,Z1125,Z1125⟩,⟨Z1825,Z5806,Z1825,Z1825⟩,⟨(R u49 Z2591 49),Z7176,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u12 Z475 12),Z4172,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1254,Z5251,Z1254,Z1254⟩,⟨Z2030,Z6198,Z2030,Z2030⟩,⟨(R u64 (R u56 Z2855 56) 64),(R (R Z7404 u80 80) u108 108),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4383,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u12 Z1416 12),Z5443,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u12 Z2246 12),Z6470,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),Z7639,(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩,⟨⟨Z960,Z4600,Z960,Z960⟩,⟨(R u29 Z1567 29),Z5598,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,(R (R Z6784 u68 68) u80 80),Z2435,Z2435⟩,Z3534⟩⟩,⟨⟨⟨Z244,Z3823,Z244,Z244⟩,⟨Z1148,Z5156,Z1148,Z1148⟩,⟨Z1850,(R Z5982 u68 68),Z1850,Z1850⟩,⟨(R u124 Z2663 124),Z7204,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u12 Z518 12),Z4214,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1330,Z5284,Z1330,Z1330⟩,⟨(R u109 Z2116 109),(R Z6266 u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z7432 u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z729,Z4446,Z729,Z729⟩,⟨(R u124 Z1454 124),Z5474,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2307 45),Z6546,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3319,Z7675,Z3319,Z3319⟩⟩,⟨⟨Z995,Z4691,Z995,Z995⟩,⟨(R u64 Z1624 64),Z5638,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2497 49),(R Z6821 u68 68),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3651,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1028,Z5078,Z1028,Z1028⟩,⟨Z1712,Z5701,Z1712,Z1712⟩,⟨(R u49 Z2524 49),(R Z6851 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z328 72),Z3970,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1195,Z5208,Z1195,Z1195⟩,⟨Z1945,Z6066,Z1945,Z1945⟩,⟨(R u126 Z2780 126),(R Z7295 u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u12 Z568 12),Z4286,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1370,Z5358,Z1370,Z1370⟩,⟨(R Z2183 u108 108),(R Z6338 u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3025,(R Z7475 u80 80),Z3025,Z3025⟩⟩,⟨⟨(R u12 Z796 12),Z4511,(R u12 Z796 12),(R u12 Z796 12)⟩,⟨(R u93 Z1494 93),Z5531,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),(R Z6642 u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3439,Z7743,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3712,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1101,Z5108,Z1101,Z1101⟩,⟨Z1799,Z5754,Z1799,Z1799⟩,⟨(R u113 Z2557 113),(R Z6942 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z406,Z4150,Z406,Z406⟩,⟨(R u56 Z1219 56),Z5234,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u39 Z1983 39),Z6146,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z7355 u108 108),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R u12 Z584 12),Z4336,(R u12 Z584 12),(R u12 Z584 12)⟩,⟨Z1400,Z5403,Z1400,Z1400⟩,⟨Z2215,Z6414,Z2215,Z2215⟩,⟨(R u124 Z3087 124),Z7526,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z928,Z4551,Z928,Z928⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5566,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6757 u68 68) u108 108),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3493,(R Z7799 u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1134,Z5132,Z1134,Z1134⟩,⟨Z1829,Z5856,Z1829,Z1829⟩,⟨(R u113 Z2605 113),(R Z7190 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z502,Z4190,Z502,Z502⟩,⟨(R u93 Z1287 93),Z5259,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6214,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z7411 u80 80),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z693,Z4402,Z693,Z693⟩,⟨Z1424,Z5449,Z1424,Z1424⟩,⟨Z2253,Z6486,Z2253,Z2253⟩,⟨(R u64 Z3216 64),Z7647,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z980,Z4620,Z980,Z980⟩,⟨(R u93 Z1581 93),Z5603,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2453,(R (R Z6789 u68 68) u80 80),Z2453,Z2453⟩,Z3540⟩⟩,⟨⟨⟨Z267,Z3848,Z267,Z267⟩,⟨Z1158,Z5164,Z1158,Z1158⟩,⟨(R Z1867 u68 68),(R Z5998 u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R Z2677 u120 120),Z7211,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z524,Z4226,Z524,Z524⟩,⟨Z1342,Z5302,Z1342,Z1342⟩,⟨Z2136,Z6286,Z2136,Z2136⟩,⟨(R u126 (R u124 Z2973 124) 126),(R Z7442 u80 80),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z748,Z4451,Z748,Z748⟩,⟨(R u29 Z1469 29),Z5489,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),Z6562,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3328,Z7688,Z3328,Z3328⟩⟩,⟨⟨Z999,Z4708,Z999,Z999⟩,⟨Z1637,Z5654,Z1637,Z1637⟩,⟨(R u113 Z2506 113),(R Z6825 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3674,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1038 u68 68),Z5088,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1737,Z5712,Z1737,Z1737⟩,⟨(R u49 Z2529 49),(R Z6859 u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z334 72),Z4126,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1199,Z5212,Z1199,Z1199⟩,⟨Z1949,Z6082,Z1949,Z1949⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7301 u80 80),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u12 Z572 12),Z4295,(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1383,Z5368,Z1383,Z1383⟩,⟨Z2187,Z6358,Z2187,Z2187⟩,⟨(R u124 Z3030 124),(R Z7483 u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4519,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1501 29),Z5536,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),Z6662,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3455,(R Z7751 u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3718,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1114,Z5115,Z1114,Z1114⟩,⟨Z1815,Z5773,Z1815,Z1815⟩,⟨(R u49 Z2576 49),(R Z7002 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4162,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1232,Z5238,Z1232,Z1232⟩,⟨(R u39 Z1990 39),Z6162,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u56 Z2847 56),Z7373,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u12 Z589 12),Z4350,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1408,Z5421,Z1408,Z1408⟩,⟨(R Z2236 u108 108),Z6430,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),(R Z7547 u108 108),(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨Z933,Z4563,Z933,Z933⟩,⟨Z1553,Z5576,Z1553,Z1553⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6772 u68 68) u108 108),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3500,(R Z7825 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3767,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1139,Z5139,Z1139,Z1139⟩,⟨Z1833,Z5939,Z1833,Z1833⟩,⟨(R u113 Z2615 113),(R Z7194 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z507 u76 76),Z4202,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1307,Z5267,Z1307,Z1307⟩,⟨(R u72 Z2069 72),(R Z6235 u80 80),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u113 Z2921 113),(R Z7417 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z714,Z4419,Z714,Z714⟩,⟨Z1440,Z5457,Z1440,Z1440⟩,⟨(R u45 Z2297 45),(R Z6506 u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7655,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z986,Z4655,Z986,Z986⟩,⟨(R u93 Z1591 93),Z5612,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6797 u68 68),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3563⟩⟩,⟨⟨⟨(R u72 Z284 72),Z3856,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1169,Z5178,Z1169,Z1169⟩,⟨Z1871,(R Z6014 u68 68),Z1871,Z1871⟩,⟨(R u113 Z2713 113),(R Z7231 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z554,Z4232,Z554,Z554⟩,⟨Z1348,Z5322,Z1348,Z1348⟩,⟨Z2151,(R Z6306 u80 80),Z2151,Z2151⟩,⟨(R u126 (R u124 Z2983 124) 126),(R Z7449 u80 80),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨(R Z773 u80 80),Z4470,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1474 29),Z5502,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),Z6582,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3339,Z7693,Z3339,Z3339⟩⟩,⟨⟨Z1003,Z5060,Z1003,Z1003⟩,⟨(R (R Z1656 u80 80) u128 128),Z5662,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2510 113),(R Z6834 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1009,Z5066,Z1009,Z1009⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5674,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6842 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3880,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1179,Z5195,Z1179,Z1179⟩,⟨Z1924,Z6038,Z1924,Z1924⟩,⟨Z2734,Z7244,Z2734,Z2734⟩⟩,⟨⟨(R Z560 u76 76),Z4251,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1356,Z5339,Z1356,Z1356⟩,⟨Z2159,(R Z6315 u80 80),Z2159,Z2159⟩,⟨(R u126 Z2989 126),(R Z7459 u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z781,Z4488,Z781,Z781⟩,⟨(R u93 Z1485 93),Z5515,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6606,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3359,(R Z7714 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3682,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1050 29),Z5096,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1760,Z5724,Z1760,Z1760⟩,⟨(R u113 Z2550 113),(R (R Z6867 u68 68) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z383 72),Z4139,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u56 Z1205 56),Z5222,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1962,Z6118,Z1962,Z1962⟩,⟨Z2831,(R Z7313 u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u12 Z577 12),Z4316,(R u12 Z577 12),(R u12 Z577 12)⟩,⟨Z1390,Z5381,Z1390,Z1390⟩,⟨Z2199,Z6382,Z2199,Z2199⟩,⟨(R u124 Z3035 124),Z7508,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z900,Z4530,Z900,Z900⟩,⟨(R u29 Z1508 29),Z5545,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2364 109),Z6702,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3463,(R Z7776 u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1121,Z5121,Z1121,Z1121⟩,⟨Z1821,Z5797,Z1821,Z1821⟩,⟨(R u49 Z2588 49),(R Z7173 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z459,Z4168,Z459,Z459⟩,⟨(R u72 Z1241 72),Z5247,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u39 Z2001 39),Z6186,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u56 Z2852 56),(R Z7399 u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4379,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1413,Z5437,Z1413,Z1413⟩,⟨Z2241,Z6458,Z2241,Z2241⟩,⟨(R u126 Z3201 126),(R Z7590 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z954,Z4588,Z954,Z954⟩,⟨(R u29 Z1564 29),Z5592,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2420 109),(R (R Z6781 u68 68) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3799,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1145,Z5150,Z1145,Z1145⟩,⟨Z1843,(R (R Z5970 u68 68) u80 80),Z1843,Z1843⟩,⟨(R u56 Z2647 56),(R Z7200 u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z512,Z4210,Z512,Z512⟩,⟨Z1327,Z5276,Z1327,Z1327⟩,⟨(R u45 Z2084 45),Z6254,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2942 u125 125),(R Z7428 u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z721 u80 80),Z4432,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u124 Z1448 124),Z5467,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2303 45),Z6538,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 (R u56 Z3284 56) 64),(R Z7669 u108 108),(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩,⟨⟨Z992,Z4674,Z992,Z992⟩,⟨Z1606,Z5632,Z1606,Z1606⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R Z6811 u68 68) u108 108),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1022,Z5073,Z1022,Z1022⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5692,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6848 u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u39 Z319 39),Z3884,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1187,Z5202,Z1187,Z1187⟩,⟨Z1940,Z6054,Z1940,Z1940⟩,⟨(R u126 Z2769 126),(R Z7274 u108 108),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z564,Z4264,Z564,Z564⟩,⟨Z1360,Z5353,Z1360,Z1360⟩,⟨Z2171,(R Z6326 u80 80),Z2171,Z2171⟩,⟨Z3018,(R (R Z7468 u80 80) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z789 12),Z4495,(R u12 Z789 12),(R u12 Z789 12)⟩,⟨(R u93 Z1490 93),Z5522,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2333 45),(R Z6630 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3433,Z7736,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1083 93),Z5104,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1765,Z5738,Z1765,Z1765⟩,⟨(R u113 Z2554 113),(R Z6876 u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 (R Z402 u68 68) 72),Z4146,(R u72 (R Z402 u68 68) 72),(R u72 (R Z402 u68 68) 72)⟩,⟨Z1212,Z5228,Z1212,Z1212⟩,⟨Z1972,Z6134,Z1972,Z1972⟩,⟨(R (R Z2837 u103 103) u120 120),Z7341,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u12 Z581 12),Z4330,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1394,Z5397,Z1394,Z1394⟩,⟨Z2211,Z6402,Z2211,Z2211⟩,⟨Z3044,Z7518,Z3044,Z3044⟩⟩,⟨⟨Z921,Z4535,Z921,Z921⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5553,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6749 u68 68) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3488,Z7782,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3741,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1128,Z5128,Z1128,Z1128⟩,⟨Z1826,Z5810,Z1826,Z1826⟩,⟨(R u113 Z2602 113),(R Z7181 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z478,Z4186,Z478,Z478⟩,⟨(R u29 Z1255 29),Z5253,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2032 39),Z6202,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u64 (R u56 Z2857 56) 64),(R Z7405 u80 80),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4384,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1418,Z5444,Z1418,Z1418⟩,⟨Z2247,Z6474,Z2247,Z2247⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),Z7643,(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩,⟨⟨Z967,Z4603,Z967,Z967⟩,⟨(R u29 Z1568 29),Z5599,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u64 Z2447 64),(R (R Z6785 u68 68) u80 80),(R u64 Z2447 64),(R u64 Z2447 64)⟩,Z3536⟩⟩,⟨⟨⟨Z247,Z3829,Z247,Z247⟩,⟨Z1149,Z5158,Z1149,Z1149⟩,⟨Z1856,(R Z5986 u68 68),Z1856,Z1856⟩,⟨(R u124 Z2668 124),(R Z7208 u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u12 Z519 12),Z4215,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1333,Z5293,Z1333,Z1333⟩,⟨(R u109 Z2121 109),Z6270,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7437 u80 80) u108 108),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z745,Z4447,Z745,Z745⟩,⟨(R u124 Z1457 124),Z5476,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2308 45),Z6550,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3320,Z7676,Z3320,Z3320⟩⟩,⟨⟨Z996,Z4692,Z996,Z996⟩,⟨(R u64 Z1625 64),Z5642,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u49 Z2498 49),(R (R Z6822 u68 68) u108 108),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3652,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1030,Z5081,Z1030,Z1030⟩,⟨Z1723,Z5708,Z1723,Z1723⟩,⟨(R u49 Z2525 49),(R Z6852 u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z329 72),Z4122,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1196,Z5209,Z1196,Z1196⟩,⟨Z1946,Z6070,Z1946,Z1946⟩,⟨(R Z2783 u120 120),(R Z7296 u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u12 Z569 12),Z4288,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1375,Z5363,Z1375,Z1375⟩,⟨(R Z2184 u108 108),(R Z6342 u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3026 124),(R Z7477 u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4512,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1496 93),Z5532,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2356 109),(R Z6646 u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3451,(R Z7748 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1107,Z5109,Z1107,Z1107⟩,⟨(R Z1812 u103 103),Z5756,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2558 113),(R Z6944 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4151,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1222 u8 8),Z5235,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u39 Z1984 39),Z6150,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 Z2844 56),Z7358,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u12 Z585 12),Z4343,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1402,Z5407,Z1402,Z1402⟩,⟨Z2229,Z6418,Z2229,Z2229⟩,⟨(R u124 Z3093 124),(R Z7532 u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z930,Z4552,Z930,Z930⟩,⟨(R u93 Z1534 93),Z5567,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2394 45),(R Z6758 u68 68),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3495,(R Z7818 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1135,Z5133,Z1135,Z1135⟩,⟨Z1830,Z5899,Z1830,Z1830⟩,⟨(R u113 Z2612 113),(R Z7191 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z503,Z4192,Z503,Z503⟩,⟨(R u93 Z1292 93),Z5261,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2042 56),Z6217,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2863 56),(R Z7412 u80 80),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z694,Z4403,Z694,Z694⟩,⟨(R u12 Z1425 12),Z5453,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u12 Z2255 12),Z6494,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3237,Z7648,Z3237,Z3237⟩⟩,⟨⟨Z983,Z4651,Z983,Z983⟩,⟨(R u93 Z1582 93),Z5607,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u64 Z2454 64),(R (R Z6791 u68 68) u80 80),(R u64 Z2454 64),(R u64 Z2454 64)⟩,Z3542⟩⟩,⟨⟨⟨(R u72 Z275 72),Z3852,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1160,Z5172,Z1160,Z1160⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z6002 u68 68) u108 108),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2681,Z7215,Z2681,Z2681⟩⟩,⟨⟨Z531,Z4227,Z531,Z531⟩,⟨Z1343,Z5306,Z1343,Z1343⟩,⟨Z2139,(R Z6294 u80 80),Z2139,Z2139⟩,⟨(R u124 Z2976 124),(R Z7444 u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z750,Z4452,Z750,Z750⟩,⟨(R u29 Z1470 29),Z5493,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2315 109),Z6570,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3333,Z7689,Z3333,Z3333⟩⟩,⟨⟨Z1000,Z5057,Z1000,Z1000⟩,⟨(R Z1653 u80 80),Z5656,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2507 113),(R Z6829 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨Z35,Z3675,Z35,Z35⟩,⟨(R Z1040 u68 68),Z5089,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1749,Z5716,Z1749,Z1749⟩,⟨(R u49 Z2530 49),(R (R Z6863 u68 68) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z340,Z4128,Z340,Z340⟩,⟨Z1200,Z5215,Z1200,Z1200⟩,⟨Z1950,Z6086,Z1950,Z1950⟩,⟨(R u56 Z2796 56),(R Z7302 u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u12 Z573 12),Z4296,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1384,Z5372,Z1384,Z1384⟩,⟨(R Z2188 u108 108),Z6362,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3031 124),(R Z7484 u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4520,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1502 29),Z5537,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2360 109),Z6666,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3456,Z7754,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3719,Z88,Z88⟩,⟨Z1117,Z5116,Z1117,Z1117⟩,⟨(R Z1817 u103 103),Z5774,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2578 49),Z7064,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4163,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u72 Z1233 72),Z5240,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u39 Z1994 39),Z6170,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z7378 u108 108),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u12 Z591 12),Z4351,(R u12 Z591 12),(R u12 Z591 12)⟩,⟨Z1409,Z5426,Z1409,Z1409⟩,⟨(R Z2237 u108 108),Z6434,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z7570,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨Z934,Z4566,Z934,Z934⟩,⟨(R u29 Z1554 29),Z5580,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2398 45),(R Z6773 u68 68),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3505,Z7833,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3773,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1140,Z5141,Z1140,Z1140⟩,⟨Z1834,(R Z5954 u68 68),Z1834,Z1834⟩,⟨(R u113 Z2616 113),(R (R Z7195 u80 80) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z508 u76 76),Z4203,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1309,Z5268,Z1309,Z1309⟩,⟨(R u72 Z2071 72),Z6238,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u113 Z2927 113),(R Z7419 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z715,Z4424,Z715,Z715⟩,⟨Z1441,Z5458,Z1441,Z1441⟩,⟨(R u45 Z2298 45),Z6510,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7656,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z988,Z4656,Z988,Z988⟩,⟨(R u93 Z1592 93),Z5616,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6798 u68 68),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3564⟩⟩,⟨⟨⟨(R u72 Z285 72),Z3861,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1170,Z5182,Z1170,Z1170⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6018 u68 68),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2714 113),Z7232,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z555,Z4234,Z555,Z555⟩,⟨Z1349,Z5328,Z1349,Z1349⟩,⟨Z2152,(R Z6309 u80 80),Z2152,Z2152⟩,⟨(R u126 (R u124 Z2984 124) 126),(R Z7450 u80 80),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨(R Z774 u80 80),Z4471,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1476 29),Z5510,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2321 109),Z6586,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3351,(R Z7698 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z1004,Z5061,Z1004,Z1004⟩,⟨(R (R Z1657 u80 80) u128 128),Z5663,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2511 113),(R Z6835 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28911 ok28911)
