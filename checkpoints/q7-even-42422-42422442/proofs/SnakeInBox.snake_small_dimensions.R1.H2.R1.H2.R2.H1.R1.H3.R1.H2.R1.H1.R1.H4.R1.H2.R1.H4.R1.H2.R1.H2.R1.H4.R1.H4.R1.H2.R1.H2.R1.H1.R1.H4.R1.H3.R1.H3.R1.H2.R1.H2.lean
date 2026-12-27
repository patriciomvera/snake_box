import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s21120 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123151745310750) (lf 57349) (lf 57349)) (node (lf 59926672416805) (lf 9298167914032467279916) (lf 59926672416805) (lf 59926672416805)) (lf 5839167571) (lf 2072701)) (node (node (lf 9731907719) (lf 85771570888732) (lf 9731907719) (lf 9731907719)) (node (lf 65424767508519) (lf 85221278351368) (lf 65424767508519) (lf 65424767508519)) (lf 1663131) (lf 3195157)) (node (node (lf 936828446616682632) (lf 783712100156686364) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362575917) (lf 1062939682415673380) (lf 4362575917) (lf 4362575917)) (lf 7047258181) (lf 3178821)) (node (node (lf 990895282651873428) (lf 1008906378532012062) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1630279) (lf 9076861010750892507148) (lf 1630279) (lf 1630279)) (lf 140203773485231) (lf 3441021))) (node (node (node (lf 872488965) (lf 864785690951942188) (lf 872488965) (lf 872488965)) (node (lf 61026184060967) (lf 9371954891426951331886) (lf 61026184060967) (lf 61026184060967)) (lf 102762974726246480931749908) (lf 9445881521099734106334)) (node (node (lf 5033287691) (lf 117657408552990) (lf 5033287691) (lf 5033287691)) (node (lf 9076653869361651925158) (lf 85221546786828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16980353237) (lf 3211553)) (node (node (lf 12147925139) (lf 7084333436405832597532) (lf 12147925139) (lf 12147925139)) (node (lf 12684992669) (lf 10402594864) (lf 12684992669) (lf 12684992669)) (lf 7047274567) (lf 3539277)) (node (node (lf 1351717) (lf 1008923970718318622) (lf 1351717) (lf 1351717)) (node (lf 13758980235) (lf 7674728330355460833316) (lf 13758980235) (lf 13758980235)) (lf 2007157) (lf 94568939913260))) (node (node (node (lf 11074183301) (lf 918833285130903604) (lf 11074183301) (lf 11074183301)) (node (lf 167129056133164) (lf 9372080996614564446262) (lf 167129056133164) (lf 167129056133164)) (lf 65426781003799) (lf 17249067201)) (node (node (lf 95118293049483) (lf 810743600102408238) (lf 95118293049483) (lf 95118293049483)) (node (lf 12953526453) (lf 882783600545136654) (lf 12953526453) (lf 12953526453)) (lf 17114603743) (lf 3522861)) (node (node (lf 10256777031044682629126) (lf 9372080982320913285148) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819292335) (lf 107762542248004) (lf 12819292335) (lf 12819292335)) (lf 197919140266084) (lf 3359067)) (node (node (lf 10846928735012479320070) (lf 1008906383364194358) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724033677) (lf 9445831958406169002064) (lf 114912724033677) (lf 114912724033677)) (lf 13798700558169410289718) (lf 138548129792067))) (node (node (node (lf 10134560903) (lf 954875276826345539) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864341) (lf 8265096220299510841420) (lf 64325255864341) (lf 64325255864341)) (lf 761931) (lf 3285391)) (node (node (lf 7527046286980976582788) (lf 918839886764146752) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 94905178124558540946620442) (lf 738675561106538518) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 843843) (lf 3408183)) (node (node (lf 12349259912) (lf 810743593928343582) (lf 12349259912) (lf 12349259912)) (node (lf 581699) (lf 130852286480472) (lf 581699) (lf 581699)) (lf 15906676909) (lf 3260777)) (node (node (lf 101716168319113) (lf 7822203208151649861676) (lf 101716168319113) (lf 101716168319113)) (lf 7449665551) (lf 17249001657) (lf 1008892084880957468)))) (node (node (node (node (lf 548883) (lf 107213927809068) (lf 548883) (lf 548883)) (node (lf 90673421238059478307651620) (lf 7084369475098456277038) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14430134419) (lf 114852675792889672121417788)) (node (node (lf 92918464454789) (lf 918820095554846748) (lf 92918464454789) (lf 92918464454789)) (node (lf 65424633159703) (lf 936833943771676680) (lf 65424633159703) (lf 65424633159703)) (lf 6510321741) (lf 3375389)) (node (node (lf 114358941221000) (lf 954848888546902044) (lf 114358941221000) (lf 114358941221000)) (node (lf 4094074909) (lf 891803996086911014) (lf 4094074909) (lf 4094074909)) (lf 7852564549) (lf 3293509)) (node (node (lf 86441664369572064459407374) (lf 963875879145439262) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1035945575395639430) (lf 936826793724870670) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040960209) (lf 3359103))) (node (node (node (lf 2483134469) (lf 954857684640227372) (lf 2483134469) (lf 2483134469)) (node (lf 91277957943850287122169894) (lf 8265105214304626065460) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 990909030104334484) (lf 9408965512754617893054)) (node (node (lf 13624270987) (lf 94569275457580) (lf 13624270987) (lf 13624270987)) (node (lf 1515577) (lf 936833944040112140) (lf 1515577) (lf 1515577)) (lf 16980353181) (lf 3309861)) (node (node (lf 14295474325) (lf 7084369465202851627036) (lf 14295474325) (lf 14295474325)) (node (lf 4362592303) (lf 134150821412912) (lf 4362592303) (lf 4362592303)) (lf 7986798663) (lf 3490127)) (node (node (lf 99517413531813) (lf 1144052852273938462) (lf 99517413531813) (lf 99517413531813)) (node (lf 42336231399437) (lf 8781587017975575740452) (lf 42336231399437) (lf 42336231399437)) (lf 16443662517) (lf 107214061830190))) (node (node (node (lf 1105927) (lf 918834384642531382) (lf 1105927) (lf 1105927)) (node (lf 12282405043) (lf 9298077853035035983936) (lf 12282405043) (lf 12282405043)) (lf 103367511432038939215151126) (lf 17249050849)) (node (node (lf 112709673787525) (lf 1135002773273673774) (lf 112709673787525) (lf 112709673787525)) (node (lf 1515701) (lf 78073580683278) (lf 1515701) (lf 1515701)) (lf 6510338137) (lf 3457327)) (node (node (lf 12282159239) (lf 100066832859166) (lf 12282159239) (lf 12282159239)) (node (lf 1581121) (lf 936857584546742342) (lf 1581121) (lf 1581121)) (lf 16040960235) (lf 3490139)) (node (node (lf 96218610196615) (lf 963875884648546368) (lf 96218610196615) (lf 96218610196615)) (node (lf 8707854109071898132676) (lf 1153055653616320600) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17114783975) (lf 107213659275292))) (node (node (node (lf 11208351879) (lf 1144026463994478659) (lf 11208351879) (lf 11208351879)) (node (lf 93091568025196665124454420) (lf 9372081008709192351820) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1827037) (lf 3514795)) (node (node (lf 9961448981879698046982) (lf 1135012668878323776) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1548443) (lf 85222218334230) (lf 1548443) (lf 1548443)) (lf 1990885) (lf 3359035)) (node (node (lf 253979) (lf 963865983540641822) (lf 253979) (lf 253979)) (node (lf 1630403) (lf 130852286480488) (lf 1630403) (lf 1630403)) (lf 139104127590605) (lf 3244397)) (node (node (lf 828755251310133384) (lf 8264952087519248678956) (lf 828755251310133384) (lf 828755251310133384)) (lf 12322920488879004368910) (lf 140753999134904) (lf 11274838046)))) (node (node (node (node (lf 1204357) (lf 107215269986368) (lf 1204357) (lf 1204357)) (node (lf 130303739125901) (lf 7896071250339426730030) (lf 130303739125901) (lf 130303739125901)) (lf 64327403610195) (lf 9445872513900345000124)) (node (node (lf 11342520453) (lf 11275468830) (lf 11342520453) (lf 11342520453)) (node (lf 93696104730988573316399126) (lf 1071941932593037320) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 8389369941) (lf 3490077)) (node (node (lf 10134659219) (lf 1144000075715035164) (lf 10134659219) (lf 10134659219)) (node (lf 8389107741) (lf 1062940781927301158) (lf 8389107741) (lf 8389107741)) (lf 15906676933) (lf 3260743)) (node (node (lf 6510092317) (lf 954875276826345502) (lf 6510092317) (lf 6510092317)) (node (lf 14027366537) (lf 7674584206371291693076) (lf 14027366537) (lf 14027366537)) (lf 140753462198480) (lf 3473791))) (node (node (node (lf 4630814725) (lf 1144008871808360492) (lf 4630814725) (lf 4630814725)) (node (lf 855780147877691534) (lf 7822284278442500816950) (lf 855780147877691534) (lf 855780147877691534)) (lf 1761367) (lf 70927023611969)) (node (node (lf 42333143932933) (lf 112161461502028) (lf 42333143932933) (lf 42333143932933)) (node (lf 12416639157) (lf 1071941932861472780) (lf 12416639157) (lf 12416639157)) (lf 6510338079) (lf 3227943)) (node (node (lf 99516339626117) (lf 7896071240443822080028) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228309023) (lf 936849887965347896) (lf 4228309023) (lf 4228309023)) (lf 16040911047) (lf 3424597)) (node (node (lf 125906229469349) (lf 1008900885806055468) (lf 125906229469349) (lf 125906229469349)) (node (lf 59928551661581) (lf 891820484265033796) (lf 59928551661581) (lf 59928551661581)) (lf 16443547861) (lf 107215269789760))) (node (node (node (lf 4764803079) (lf 918841539252813888) (lf 4764803079) (lf 4764803079)) (node (lf 16308953267) (lf 9298113881832055013440) (lf 16308953267) (lf 16308953267)) (lf 1108007568553951382) (lf 2105569)) (node (node (lf 95118293049477) (lf 918833289694380084) (lf 95118293049477) (lf 95118293049477)) (node (lf 1515689) (lf 1130534357884059662) (lf 1515689) (lf 1515689)) (lf 106390194929471084095537232) (lf 3211569)) (node (node (lf 10134659209) (lf 123156577386526) (lf 10134659209) (lf 10134659209)) (node (lf 8657575993) (lf 1071965573368102982) (lf 8657575993) (lf 8657575993)) (lf 68726792233005) (lf 3408225)) (node (node (lf 127005875364007) (lf 1008918477992099916) (lf 127005875364007) (lf 127005875364007)) (lf 8707854107422429315212) (lf 16577781943) (lf 819740898585133084))) (node (node (node (lf 13356032135) (lf 1135023662652096579) (lf 13356032135) (lf 13356032135)) (node (lf 134702322458773) (lf 9372081019704308629600) (lf 134702322458773) (lf 134702322458773)) (lf 1810587) (lf 3227913)) (node (node (lf 79174434898054) (lf 1008922874427998292) (lf 79174434898054) (lf 79174434898054)) (node (lf 1564827) (lf 90170355744804) (lf 1564827) (lf 1564827)) (lf 1892515) (lf 3506491)) (node (node (lf 1269899) (lf 918833285130780702) (lf 1269899) (lf 1269899)) (node (lf 55531042086981) (lf 1099008061853302892) (lf 55531042086981) (lf 55531042086981)) (lf 8523735143) (lf 3162487)) (node (node (lf 11745468587) (lf 7896071249239915102252) (lf 11745468587) (lf 11745468587)) (lf 14027432081) (lf 1024123) (lf 107213926793246)))) (node (node (node (node (lf 1335431) (lf 783720904101576748) (lf 1335431) (lf 1335431)) (node (lf 1062952877763674252) (lf 8265060175009817395246) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 64327135043605) (lf 115457138711704186634616894)) (node (node (lf 1384585) (lf 100065222246430) (lf 1384585) (lf 1384585)) (node (lf 100617327796375) (lf 698139315498287116) (lf 100617327796375) (lf 100617327796375)) (lf 8389369885) (lf 3440927)) (node (node (lf 46732801187861) (lf 1008898685977493532) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980123837) (lf 101163324604464) (lf 16980123837) (lf 16980123837)) (lf 15369543845) (lf 3391821)) (node (node (lf 1351843) (lf 1144026463994478622) (lf 1351843) (lf 1351843)) (node (lf 13960265864) (lf 9076861016248450646038) (lf 13960265864) (lf 13960265864)) (lf 16443662515) (lf 9664225310))) (node (node (node (lf 13221568645) (lf 1008901980485435427) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176664227982) (lf 8265096208204882935862) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 65426915254343) (lf 17249067261)) (node (node (lf 9887797121270128132100) (lf 810742500590780460) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12416639145) (lf 738675560569667598) (lf 12416639145) (lf 12416639145)) (lf 1040479) (lf 3391789)) (node (node (lf 30238650327059) (lf 8265060165114212745244) (lf 30238650327059) (lf 30238650327059)) (node (lf 8523341855) (lf 891820486613844036) (lf 8523341855) (lf 8523341855)) (lf 15503777959) (lf 3490135)) (node (node (lf 8412490009117514285188) (lf 1008901985317683246) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100344827939109294114947084) (lf 9076861042636729712710) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2023543) (lf 116557896908867))) (node (node (node (lf 2617434119) (lf 1008911876090257472) (lf 2617434119) (lf 2617434119)) (node (lf 31339638579221) (lf 9371909865326282195008) (lf 31339638579221) (lf 31339638579221)) (lf 189121973370964) (lf 3162371)) (node (node (lf 7526974222789667537028) (lf 1144013271063314484) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 516139) (lf 936833944576983060) (lf 516139) (lf 516139)) (lf 140752589668560) (lf 3391797)) (node (node (lf 101165137297544) (lf 864785690750451742) (lf 101165137297544) (lf 101165137297544)) (node (lf 140750441922748) (lf 1071971070926241872) (lf 140750441922748) (lf 140750441922748)) (lf 15906726061) (lf 3309923)) (node (node (lf 8486322021408760414342) (lf 1144037461929738336) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 5436399631) (lf 140204310192311) (lf 918841536836894748))) (node (node (node (lf 145136138895364) (lf 1144031961552699459) (lf 145136138895364) (lf 145136138895364)) (node (lf 9002839869819446395028) (lf 698139315229851656) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1728715) (lf 3195149)) (node (node (lf 79724190736521) (lf 1144037460319125600) (lf 79724190736521) (lf 79724190736521)) (node (lf 2056363) (lf 936838887815544859) (lf 2056363) (lf 2056363)) (lf 1990819) (lf 3408193)) (node (node (lf 6241361941) (lf 1135006070465789982) (lf 6241361941) (lf 6241361941)) (node (lf 11953940565910645915652) (lf 936823495189987336) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16040943791) (lf 3219847)) (node (node (lf 8633859947400709554314) (lf 7822338316140471222316) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 15101206673) (lf 2072827) (lf 112163272884254))))) (node (node (node (node (node (lf 548869) (lf 138546787147806) (lf 548869) (lf 548869)) (node (lf 59926672416781) (lf 9371954890327439704108) (lf 59926672416781) (lf 59926672416781)) (lf 14430150867) (lf 114852675792889672658419804)) (node (node (lf 11342520455) (lf 92369446895644) (lf 11342520455) (lf 11342520455)) (node (lf 65424767508503) (lf 828747552714588168) (lf 65424767508503) (lf 65424767508503)) (lf 9224371956932425629850) (lf 3277077)) (node (node (lf 936828446616682632) (lf 810733698323562524) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362575901) (lf 1071946881670430756) (lf 4362575901) (lf 4362575901)) (lf 7047258149) (lf 3195205)) (node (node (lf 990895282651873420) (lf 1135007169977434142) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12027736550504384708614) (lf 9445408583757311688718) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 140203773452463) (lf 3473789))) (node (node (node (lf 1409359877) (lf 878307491996762156) (lf 1409359877) (lf 1409359877)) (node (lf 61026184060943) (lf 8264961099116549947444) (lf 61026184060943) (lf 61026184060943)) (lf 102762974726248130400518164) (lf 9445881521099734106302)) (node (node (lf 9597722763) (lf 123154966773790) (lf 9597722763) (lf 9597722763)) (node (lf 9076653869361651925142) (lf 828747552983023628) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14832803997) (lf 3178789)) (node (node (lf 14295408787) (lf 8264925057125391384604) (lf 14295408787) (lf 14295408787)) (node (lf 16980091053) (lf 10402725936) (lf 16980091053) (lf 16980091053)) (lf 7047274535) (lf 3359055)) (node (node (lf 10773132750418740527108) (lf 1135024762163740702) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1679437) (lf 7674737337554715590692) (lf 1679437) (lf 1679437)) (lf 68727329169461) (lf 94567664214060))) (node (node (node (lf 13221666949) (lf 963869282075697204) (lf 13221666949) (lf 13221666949)) (node (lf 167130062790702) (lf 7822338327135587500096) (lf 167130062790702) (lf 167130062790702)) (lf 65426780905495) (lf 17249067201)) (node (node (lf 112710479093899) (lf 819750799357165614) (lf 112710479093899) (lf 112710479093899)) (node (lf 12953526453) (lf 891797947900542990) (lf 12953526453) (lf 12953526453)) (lf 17114587351) (lf 3359023)) (node (node (lf 10256777044238822162438) (lf 94569274638366) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 17114325175) (lf 1062957274601717828) (lf 17114325175) (lf 17114325175)) (lf 24160051302) (lf 3391835)) (node (node (lf 10847144907794593103878) (lf 1144014372185554998) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130306155323533) (lf 140746079141976) (lf 130306155323533) (lf 130306155323533)) (lf 17114783987) (lf 139647641436227))) (node (node (node (lf 11208302727) (lf 963882476215304259) (lf 11208302727) (lf 11208302727)) (node (lf 93089501971846011145191444) (lf 9298113888429124780108) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 761883) (lf 3293443)) (node (node (lf 1171471) (lf 954868683783176256) (lf 1171471) (lf 1171471)) (node (lf 1564861) (lf 747682760361295894) (lf 1564861) (lf 1564861)) (lf 106994141370981130044981282) (lf 3424567)) (node (node (lf 12349243528) (lf 864786790262095902) (lf 12349243528) (lf 12349243528)) (node (lf 614467) (lf 140746079010843) (lf 614467) (lf 614467)) (lf 16980484301) (lf 3309929)) (node (node (lf 828755251310133384) (lf 8264925065921484406828) (lf 828755251310133384) (lf 828755251310133384)) (lf 12322920488879407054918) (lf 17248985273) (lf 1134992876326379548)))) (node (node (node (node (lf 77978150488493595035746308) (lf 95668787241006) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651596) (lf 8264961095818015064110) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 8929188018558074372242) (lf 114852565098911132447113276)) (node (node (lf 9731907717) (lf 954848892573876252) (lf 9731907717) (lf 9731907717)) (node (lf 93694038668630720082395158) (lf 85221278679048) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 8389402717) (lf 3391773)) (node (node (lf 1543675923) (lf 963856087935860764) (lf 1543675923) (lf 1543675923)) (node (lf 8389107765) (lf 936839992360697894) (lf 8389107765) (lf 8389107765)) (lf 7852564517) (lf 3342661)) (node (node (lf 4362330141) (lf 1008911876090232862) (lf 4362330141) (lf 4362330141)) (node (lf 14027382981) (lf 1098956382189322254) (lf 14027382981) (lf 14027382981)) (lf 17248936145) (lf 3383707))) (node (node (node (lf 4630618117) (lf 963864884029186092) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943850287122169870) (lf 9298167918430513791028) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1098999269653364884) (lf 2105473)) (node (node (lf 7453250302387237781643) (lf 95668787085358) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737953558581) (lf 85221547114508) (lf 35737953558581) (lf 35737953558581)) (lf 6510338135) (lf 3326245)) (node (node (lf 12147925125) (lf 8264961085922410414108) (lf 12147925125) (lf 12147925125)) (node (lf 4362592287) (lf 135250333057072) (lf 4362592287) (lf 4362592287)) (lf 7986798631) (lf 3539279)) (node (node (lf 95119098552453) (lf 783720904437121068) (lf 95119098552453) (lf 95119098552453)) (node (lf 59928820162629) (lf 9002947946860493013028) (lf 59928820162629) (lf 59928820162629)) (lf 16980549861) (lf 98965710725172))) (node (node (node (lf 1006706695) (lf 1008906378532118582) (lf 1006706695) (lf 1006706695)) (node (lf 12148170899) (lf 9371864829330008408128) (lf 12148170899) (lf 12148170899)) (lf 135804116066455) (lf 17249050817)) (node (node (lf 95118293082253) (lf 1144009972528431150) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953526441) (lf 85221681463310) (lf 12953526441) (lf 12953526441)) (lf 6510288977) (lf 3506479)) (node (node (lf 14429642887) (lf 105564391079966) (lf 14429642887) (lf 14429642887)) (node (lf 4362592313) (lf 108857557303323) (lf 4362592313) (lf 4362592313)) (lf 15906726059) (lf 3539291)) (node (node (lf 127005338443943) (lf 1008911880922333248) (lf 127005338443943) (lf 127005338443943)) (node (lf 8117504253868195217548) (lf 1108015258624950376) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17114783959) (lf 878296495806578716))) (node (node (node (lf 13355835527) (lf 963886874261880899) (lf 13355835527) (lf 13355835527)) (node (lf 134702322573461) (lf 9371954912317672259668) (lf 134702322573461) (lf 134702322573461)) (lf 1810643) (lf 3547567)) (node (node (lf 96216999387275) (lf 1144019868133081152) (lf 96216999387275) (lf 96216999387275)) (node (lf 2056381) (lf 1062934734277804054) (lf 2056381) (lf 2056381)) (lf 1876163) (lf 3391803)) (node (node (lf 221203) (lf 1008901980485435422) (lf 221203) (lf 221203)) (node (lf 1663171) (lf 134150821412968) (lf 1663171) (lf 1663171)) (lf 139104127590573) (lf 3309933)) (node (node (lf 101166412513416) (lf 7084369473998944649260) (lf 101166412513416) (lf 101166412513416)) (lf 1712209) (lf 16510779576) (lf 13087604766)))) (node (node (node (node (lf 1597573) (lf 112161461657676) (lf 1597573) (lf 1597573)) (node (lf 130303739076749) (lf 8265006131814288850990) (lf 130303739076749) (lf 130303739076749)) (lf 64327403610181) (lf 9445872513899808129212)) (node (node (lf 11342585993) (lf 94567664025630) (lf 11342585993) (lf 11342585993)) (node (lf 101717107859607) (lf 1098963530357309448) (lf 101717107859607) (lf 101717107859607)) (lf 6241820701) (lf 3522845)) (node (node (lf 12013707411) (lf 774711505353801756) (lf 12013707411) (lf 12013707411)) (node (lf 12953559221) (lf 1071947981182058534) (lf 12953559221) (lf 12953559221)) (lf 15906676901) (lf 3293511)) (node (node (lf 158336117375004) (lf 963882476215304222) (lf 158336117375004) (lf 158336117375004)) (node (lf 13960265924) (lf 9076861015148939018260) (lf 13960265924) (lf 13960265924)) (lf 17181819088) (lf 3506559))) (node (node (node (lf 9463472261) (lf 864786790463569966) (lf 9463472261) (lf 9463472261)) (node (lf 1071961176664260774) (lf 8265006136212335362102) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 48934106587207) (lf 70926889394241)) (node (node (lf 42334217674757) (lf 117659019640918) (lf 42334217674757) (lf 42334217674757)) (node (lf 12416639157) (lf 1098963530625744908) (lf 12416639157) (lf 12416639157)) (lf 778327) (lf 3309863)) (node (node (lf 117110136348821) (lf 8265006121918684200988) (lf 117110136348821) (lf 117110136348821)) (node (lf 8523341879) (lf 101165472481336) (lf 8523341879) (lf 8523341879)) (lf 16040911015) (lf 3473749)) (node (node (lf 125905424130181) (lf 819750800967778350) (lf 125905424130181) (lf 125905424130181)) (node (lf 100344827939109294114947140) (lf 9445624786226239815748) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16443547829) (lf 112161125957708))) (node (node (node (lf 1543626759) (lf 954868679756505152) (lf 1543626759) (lf 1543626759)) (node (lf 8929043885775664726162) (lf 9371900858127027437632) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1108003719927611542) (lf 2105537)) (node (node (lf 112710479093893) (lf 954862086713409588) (lf 112710479093893) (lf 112710479093893)) (node (lf 499739) (lf 1152999578523361294) (lf 499739) (lf 499739)) (lf 123709958095056) (lf 3244337)) (node (node (lf 12416376981) (lf 138549740404766) (lf 12416376981) (lf 12416376981)) (node (lf 96718788228421268288241712) (lf 114355115524123) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 13429720636300764741676) (lf 3473761)) (node (node (lf 127005875298439) (lf 1008922876038611028) (lf 127005875298439) (lf 127005875298439)) (lf 8707854109071898083468) (lf 16577650871) (lf 864776894657355804))) (node (node (node (lf 7305658333200028598407) (lf 1144030862041055299) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6936804533563976614036) (lf 129752774959212) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1827027) (lf 3260681)) (node (node (lf 95667176464522) (lf 1135023663994601556) (lf 95667176464522) (lf 95667176464522)) (node (lf 1466539) (lf 882795697320525860) (lf 1466539) (lf 1466539)) (lf 1990891) (lf 3522875)) (node (node (lf 1286173) (lf 954862082686615582) (lf 1286173) (lf 1286173)) (node (lf 46734412128261) (lf 1108015261108060268) (lf 46734412128261) (lf 46734412128261)) (lf 7449927727) (lf 3252619)) (node (node (lf 11611234443) (lf 8265006130714777223212) (lf 11611234443) (lf 11611234443)) (lf 15101206733) (lf 1040507) (lf 98960543219742)))) (node (node (node (node (lf 1204363) (lf 878297596391964716) (lf 1204363) (lf 1204363)) (node (lf 8707709974640019669132) (lf 8265096203806836424750) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 102762974726248130400632900) (lf 115457138711704186097745982)) (node (node (lf 1138699) (lf 105562780467230) (lf 1138699) (lf 1138699)) (node (lf 105015642742935) (lf 698140415009931276) (lf 105015642742935) (lf 105015642742935)) (lf 16980386013) (lf 3473695)) (node (node (lf 10182836931262867980292) (lf 7084324429206577840156) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12685058221) (lf 107762541953072) (lf 12685058221) (lf 12685058221)) (lf 1892455) (lf 3440973)) (node (node (lf 1368227) (lf 963886874261880862) (lf 1368227) (lf 1368227)) (node (lf 13960249480) (lf 7674593222366639472676) (lf 13960249480) (lf 13960249480)) (lf 16577880243) (lf 13087408158))) (node (node (node (lf 10000375941) (lf 1008901980485607470) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959233624260750) (lf 8265105215404137693238) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 48934106488855) (lf 141304359002305)) (node (node (lf 86321394720907) (lf 864785696119324716) (lf 86321394720907) (lf 86321394720907)) (node (lf 12416639145) (lf 747682759824424974) (lf 12416639145) (lf 12416639145)) (lf 778271) (lf 3440941)) (node (node (lf 47832446984211) (lf 9298113862040845713436) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953575607) (lf 936856485035114564) (lf 12953575607) (lf 12953575607)) (lf 197919140266084) (lf 3178841)) (node (node (lf 8412526037914533249156) (lf 864790095776448564) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344827939107644646129676) (lf 114356189331536) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 69826975031351) (lf 117657408553027))) (node (node (node (lf 4764917767) (lf 1008913531800387648) (lf 4764917767) (lf 4764917767)) (node (lf 29140480991253) (lf 9298167925027583557696) (lf 29140480991253) (lf 29140480991253)) (lf 189122443157590) (lf 3187075)) (node (node (lf 7527046280383705464964) (lf 864791193677463606) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 417835) (lf 85222084116500) (lf 417835) (lf 417835)) (lf 140752589652176) (lf 3424565)) (node (node (lf 10067542152) (lf 918828887084204062) (lf 10067542152) (lf 10067542152)) (node (lf 140750441922744) (lf 1153035864219058256) (lf 140750441922744) (lf 140750441922744)) (lf 139104127639725) (lf 3178857)) (node (node (lf 8486322024707295297670) (lf 1144052855092527228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7449747471) (lf 9372058511608756486326) (lf 954848888547205148))) (node (node (node (lf 145136138895364) (lf 1135030259721961539) (lf 145136138895364) (lf 145136138895364)) (node (lf 9002857885867424645268) (lf 698140414741495816) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 2056403) (lf 3244301)) (node (node (lf 114908697059469) (lf 1144052853481914492) (lf 114908697059469) (lf 114908697059469)) (node (lf 9224227824150015983770) (lf 936838890701586468) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 8929278100447367282850) (lf 3473729)) (node (node (lf 85837127663780156267462668) (lf 918834384642424862) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14295867589) (lf 1152996279988191240) (lf 14295867589) (lf 14295867589)) (lf 17114718439) (lf 3375485)) (node (node (lf 1417261) (lf 8265060173910305767468) (lf 1417261) (lf 1417261)) (lf 1712273) (lf 2089211) (lf 116553870237726))))) (node (node (node (node (node (lf 90119) (lf 139646432993310) (lf 90119) (lf 90119)) (node (lf 59926403915789) (lf 7084360467899201519662) (lf 59926403915789) (lf 59926403915789)) (lf 14295916691) (lf 114852675792889672658419772)) (node (node (lf 1122439) (lf 774704907478728732) (lf 1122439) (lf 1122439)) (node (lf 30239992635415) (lf 882790748243132424) (lf 30239992635415) (lf 30239992635415)) (lf 1810525) (lf 3162391)) (node (node (lf 114358941237388) (lf 864776894657314844) (lf 114358941237388) (lf 114358941237388)) (node (lf 8389140541) (lf 91269867372582) (lf 8389140541) (lf 8389140541)) (lf 7315693637) (lf 3227973)) (node (node (lf 8117414155484147122316) (lf 918839882200645662) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15503909063) (lf 7674584203072756809742) (lf 15503909063) (lf 15503909063)) (lf 1144045712696983726) (lf 3506557))) (node (node (node (lf 2483101701) (lf 918828892922937388) (lf 2483101701) (lf 2483101701)) (node (lf 61026049777679) (lf 7527136372163099492404) (lf 61026049777679) (lf 61026049777679)) (lf 134704470204565) (lf 9445881521099733975230)) (node (node (lf 11476770955) (lf 138548129792030) (lf 11476770955) (lf 11476770955)) (node (lf 9076626847213796245654) (lf 882790748511567884) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16980353229) (lf 3195173)) (node (node (lf 10537312389) (lf 7084360458003596869660) (lf 10537312389) (lf 10537312389)) (node (lf 16980091037) (lf 129752774836272) (lf 16980091037) (lf 16980091037)) (lf 7449927751) (lf 3408207)) (node (node (lf 10773348923200854310916) (lf 1135030259721961502) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388921925) (lf 936838888352776228) (lf 44535388921925) (lf 44535388921925)) (lf 16980549875) (lf 107213927612460))) (node (node (node (lf 13221798021) (lf 1008905279020490804) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 7896125303430559924288) (lf 1466419) (lf 1466419)) (lf 103367511432038939215151174) (lf 141304358772929)) (node (node (lf 86321394720901) (lf 864786795630952494) (lf 86321394720901) (lf 86321394720901)) (node (lf 12416622761) (lf 936833944174329870) (lf 12416622761) (lf 12416622761)) (lf 139653010940118) (lf 3408175)) (node (node (lf 12282159251) (lf 95668786282526) (lf 12282159251) (lf 12282159251)) (node (lf 17114325167) (lf 1071964473856475204) (lf 17114325167) (lf 17114325167)) (lf 24160051300) (lf 3440987)) (node (node (lf 10847144912192639614982) (lf 918839888374759488) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121509793800333) (lf 1108015258624950360) (lf 121509793800333) (lf 121509793800333)) (lf 16577880279) (lf 85766403506204))) (node (node (node (lf 13355786375) (lf 1008918473160097859) (lf 13355786375) (lf 13355786375)) (node (lf 93091568025198314593337380) (lf 9298167931624653324364) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 680011) (lf 3350935)) (node (node (lf 2080497675) (lf 963875883037933632) (lf 2080497675) (lf 2080497675)) (node (lf 1548467) (lf 85222217875478) (lf 1548467) (lf 1548467)) (lf 1892581) (lf 3178809)) (node (node (lf 1269787) (lf 918829986595848222) (lf 1269787) (lf 1269787)) (node (lf 680003) (lf 140746079297624) (lf 680003) (lf 680003)) (lf 16980484269) (lf 3342697)) (node (node (lf 101166412513444) (lf 7084360466799689891884) (lf 101166412513444) (lf 101166412513444)) (lf 12322848423588385046542) (lf 17181884660) (lf 1144000075715338268)))) (node (node (node (node (lf 1106053) (lf 105564391891008) (lf 1106053) (lf 1106053)) (node (lf 90673421238057828838834188) (lf 7527136368864564609070) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1744981) (lf 9445872513900345131228)) (node (node (lf 11342520453) (lf 1008892088102420508) (lf 11342520453) (lf 11342520453)) (node (lf 93696104730989123407855654) (lf 85221278810120) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 6510321693) (lf 3440925)) (node (node (lf 5570224147) (lf 1008892084880654364) (lf 5570224147) (lf 5570224147)) (node (lf 4094009373) (lf 91269867700262) (lf 4094009373) (lf 4094009373)) (lf 6778560549) (lf 3162439)) (node (node (lf 6509813789) (lf 1135012667535654942) (lf 6509813789) (lf 6509813789)) (node (lf 13356277897) (lf 1152999578523074574) (lf 13356277897) (lf 13356277897)) (lf 17181819116) (lf 3408255))) (node (node (node (lf 2483200005) (lf 1008900880973979692) (lf 2483200005) (lf 2483200005)) (node (lf 91277957943849737030778894) (lf 9371954894725486215220) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1098995421161226388) (lf 70927023841377)) (node (node (lf 1155085) (lf 98967321968692) (lf 1155085) (lf 1155085)) (node (lf 171528109367350) (lf 85221547245580) (lf 171528109367350) (lf 171528109367350)) (lf 794719) (lf 3162407)) (node (node (lf 14295408773) (lf 7527136358968959959068) (lf 14295408773) (lf 14295408773)) (node (lf 8523358271) (lf 140746079297584) (lf 8523358271) (lf 8523358271)) (lf 6912794663) (lf 3375445)) (node (node (lf 125905692598437) (lf 864785697729937452) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535388872717) (lf 9076734923155465437220) (lf 44535388872717) (lf 44535388872717)) (lf 16980549845) (lf 105564056191040))) (node (node (node (lf 1543577607) (lf 1135007169977540662) (lf 1543577607) (lf 1543577607)) (node (lf 16308936883) (lf 7896161332227578953792) (lf 16308936883) (lf 16308936883)) (lf 1108007568553951430) (lf 17249050849)) (node (node (lf 112710479126669) (lf 819754097892048948) (lf 112710479126669) (lf 112710479126669)) (node (lf 12953526441) (lf 1062934733740933134) (lf 12953526441) (lf 12953526441)) (lf 8657838169) (lf 3522863)) (node (node (lf 14429905047) (lf 112161460944926) (lf 14429905047) (lf 14429905047)) (node (lf 4362543153) (lf 108862053875782) (lf 4362543153) (lf 4362543153)) (lf 9224444023324234301610) (lf 3318163)) (node (node (lf 100616656707719) (lf 1135012670488936512) (lf 100616656707719) (lf 100616656707719)) (lf 8707800064226900869260) (lf 17114783927) (lf 783715955829489692))) (node (node (node (lf 11208417415) (lf 963886881576763476) (lf 11208417415) (lf 11208417415)) (node (lf 101716973625493) (lf 9372081013107238862932) (lf 101716973625493) (lf 101716973625493)) (lf 1810635) (lf 3178761)) (node (node (lf 96216999387271) (lf 954875280852942924) (lf 96216999387271) (lf 96216999387271)) (node (lf 1564851) (lf 1071941933532561430) (lf 1564851) (lf 1564851)) (lf 1990887) (lf 3440955)) (node (node (lf 1286299) (lf 1135002771930857502) (lf 1286299) (lf 1286299)) (node (lf 1728707) (lf 135250333057128) (lf 1728707) (lf 1728707)) (lf 9298226494919463764140) (lf 3285391)) (node (node (lf 101166412497032) (lf 8264961094718503436332) (lf 101166412497032) (lf 101166412497032)) (lf 6510223437) (lf 17181884600) (lf 94568939094046)))) (node (node (node (node (lf 1138823) (lf 112163273637964) (lf 1138823) (lf 1138823)) (node (lf 846771849111306380) (lf 9298023799943902789678) (lf 846771849111306380) (lf 846771849111306380)) (lf 48933972254741) (lf 9335178535360133824700)) (node (node (lf 1187977) (lf 95667175669790) (lf 1187977) (lf 1187977)) (node (lf 135802102669479) (lf 1107970729612066824) (lf 135802102669479) (lf 135802102669479)) (lf 8389369933) (lf 3359007)) (node (node (lf 7748434236364146507923) (lf 783718704608559132) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559213) (lf 1107976778201088038) (lf 12953559213) (lf 12953559213)) (lf 16443547845) (lf 3342663)) (node (node (lf 303139) (lf 1008918473160097822) (lf 303139) (lf 303139)) (node (lf 114362498449544) (lf 7674584207470803320854) (lf 114362498449544) (lf 114362498449544)) (lf 17181802704) (lf 3539327))) (node (node (node (lf 10000343173) (lf 918829992434565166) (lf 10000343173) (lf 10000343173)) (node (lf 1071952929991475342) (lf 9298023804341949300790) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 48934106587159) (lf 1729453183866994784)) (node (node (lf 42334217805837) (lf 123156577779808) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953526455) (lf 1107970729880502284) (lf 12953526455) (lf 12953526455)) (lf 8523604055) (lf 3326247)) (node (node (lf 7822230220957683957892) (lf 9298023790048298139676) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228243487) (lf 1062950677531951160) (lf 4228243487) (lf 4228243487)) (lf 16577781959) (lf 3359063)) (node (node (lf 99517413499013) (lf 864786797241565230) (lf 99517413499013) (lf 99517413499013)) (node (lf 100344237589254090412032012) (lf 9445669822222513602628) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16443416757) (lf 112159850332227))) (node (node (node (lf 2617368583) (lf 963875879145463872) (lf 2617368583) (lf 2617368583)) (node (lf 1482805) (lf 8265105220901695832128) (lf 1482805) (lf 1482805)) (lf 1108007568553853078) (lf 17248821441)) (node (node (lf 112711552966797) (lf 1008905282241953844) (lf 112711552966797) (lf 112711552966797)) (node (lf 1007677) (lf 85222083657748) (lf 1007677) (lf 1007677)) (lf 140752589668572) (lf 3309873)) (node (node (lf 12416376969) (lf 139649252048926) (lf 12416376969) (lf 12416376969)) (node (lf 106115624304824) (lf 114359612014672) (lf 106115624304824) (lf 106115624304824)) (lf 16980484331) (lf 3490145)) (node (node (lf 8486322024707362447522) (lf 1008923975550238806) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 5436432399) (lf 140204310421719) (lf 864776894858919964))) (node (node (node (lf 1122313) (lf 1008923970718318659) (lf 1122313) (lf 1122313)) (node (lf 9002857885867424759972) (lf 698134917183275016) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1827019) (lf 3293449)) (node (node (lf 95667176464518) (lf 1008923973939626070) (lf 95667176464518) (lf 95667176464518)) (node (lf 1466523) (lf 891802896575283236) (lf 1466523) (lf 1466523)) (lf 1925315) (lf 3350935)) (node (node (lf 1946329101) (lf 963869282075574302) (lf 1946329101) (lf 1946329101)) (node (lf 11953868503918561476612) (lf 1108016360619688046) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 8523735087) (lf 3449251)) (node (node (lf 11745452171) (lf 9298023798844391161900) (lf 11745452171) (lf 11745452171)) (lf 14027432081) (lf 1007731) (lf 105557613084702)))) (node (node (node (node (lf 7158066364012550996100) (lf 810742495423397932) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 8265105211006091182126) (lf 1433647) (lf 1433647)) (lf 102762089264516544363790356) (lf 115457101795695841518534718)) (node (node (lf 1006739467) (lf 112159850332190) (lf 1006739467) (lf 1006739467)) (node (lf 135801968320663) (lf 738675560435449868) (lf 135801968320663) (lf 135801968320663)) (lf 15101304989) (lf 3490079)) (node (node (lf 10182981046450943836164) (lf 7527046286976412385308) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12685058205) (lf 108862053597232) (lf 12685058205) (lf 12685058205)) (lf 7449944167) (lf 3457357)) (node (node (lf 1400995) (lf 1008922871206674462) (lf 1400995) (lf 1400995)) (node (lf 630859) (lf 936838887815643172) (lf 630859) (lf 630859)) (lf 16309182643) (lf 11275624592))) (node (node (node (lf 11074117765) (lf 1135014320159031342) (lf 11074117765) (lf 11074117765)) (node (lf 35737416622125) (lf 9298167919530025418806) (lf 35737416622125) (lf 35737416622125)) (lf 65426915254295) (lf 2105599)) (node (node (lf 95117487743115) (lf 918828891647868972) (lf 95117487743115) (lf 95117487743115)) (node (lf 1515703) (lf 85221681004558) (lf 1515703) (lf 1515703)) (lf 8523603999) (lf 3457325)) (node (node (lf 47832447049751) (lf 9298167905236374257692) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953575599) (lf 107758045659163) (lf 12953575599) (lf 12953575599)) (lf 197919140266084) (lf 3211609)) (node (node (lf 8412526040113556504708) (lf 1008905283852566580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100344827939109294114897932) (lf 9076861048134287851600) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 65427854778423) (lf 123154966773827))) (node (node (node (lf 4765048839) (lf 1135012667535679552) (lf 4765048839) (lf 4765048839)) (node (lf 64324987412517) (lf 9371954901322555981888) (lf 64324987412517) (lf 64324987412517)) (lf 189122443157588) (lf 3195139)) (node (node (lf 7527046286980976582794) (lf 1008906381753581622) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 417819) (lf 1062934734143586324) (lf 417819) (lf 417819)) (lf 843877) (lf 3473717)) (node (node (lf 12349259924) (lf 963864884028997662) (lf 12349259924) (lf 12349259924)) (node (lf 140750441906360) (lf 10402725976) (lf 140750441906360) (lf 140750441906360)) (lf 16980484325) (lf 3211625)) (node (node (lf 92919941079177) (lf 7084333445201925619756) (lf 92919941079177) (lf 92919941079177)) (lf 5033746447) (lf 17249001717) (lf 963877533110681628))) (node (node (node (lf 17716813830) (lf 1144037459110920259) (lf 17716813830) (lf 17716813830)) (node (lf 1499191) (lf 738675560167014408) (lf 1499191) (lf 1499191)) (lf 1728667) (lf 3162383)) (node (node (lf 114908697059465) (lf 92369445961756) (lf 114908697059465) (lf 114908697059465)) (node (lf 1548349) (lf 90170356072484) (lf 1548349) (lf 1548349)) (lf 7315726437) (lf 3522881)) (node (node (lf 846763051944411276) (lf 954863182198259742) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15369609413) (lf 9076861008551869251592) (lf 15369609413) (lf 15369609413)) (lf 16040911023) (lf 3391869)) (node (node (lf 26941055131685) (lf 8265096202707324796972) (lf 26941055131685) (lf 26941055131685)) (lf 15101206673) (lf 2056435) (lf 117653516083230))))) (node (node (node (node (node (lf 548871) (lf 94569275613228) (lf 548871) (lf 548871)) (node (lf 90671650296583557193433100) (lf 8264952088618760306734) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 16309215443) (lf 114852675792889672658288700)) (node (node (lf 9731907717) (lf 864776900026302492) (lf 9731907717) (lf 9731907717)) (node (lf 34638307581975) (lf 891797947497889800) (lf 34638307581975) (lf 34638307581975)) (lf 6510321749) (lf 3277079)) (node (node (lf 114358941237384) (lf 918820090991067164) (lf 114358941237384) (lf 114358941237384)) (node (lf 4094074925) (lf 882796796832153638) (lf 4094074925) (lf 4094074925)) (lf 7315693605) (lf 3260741)) (node (node (lf 2080563215) (lf 954868679756480542) (lf 2080563215) (lf 2080563215)) (node (lf 14430036103) (lf 9076626824669780443150) (lf 14430036103) (lf 14430036103)) (lf 17248936173) (lf 3539325))) (node (node (node (lf 4630585349) (lf 918841537910636588) (lf 4630585349) (lf 4630585349)) (node (lf 91276186993368266130636814) (lf 8265006135112823734324) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 1098999269653364932) (lf 9445881521099197104318)) (node (node (lf 13624254603) (lf 139647641436190) (lf 13624254603) (lf 13624254603)) (node (lf 9076653869361651826838) (lf 891797947766325260) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14832738461) (lf 3227941)) (node (node (lf 12147990677) (lf 8264952078723155656732) (lf 12147990677) (lf 12147990677)) (node (lf 4362592311) (lf 130852286480432) (lf 4362592311) (lf 4362592311)) (lf 7449927719) (lf 3457359)) (node (node (lf 10773348927598900822020) (lf 1144037459110920222) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928551710789) (lf 936838889426518052) (lf 59928551710789) (lf 59928551710789)) (lf 16443662549) (lf 95668451541038))) (node (node (node (lf 7231862348606289805445) (lf 1144013269854871604) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3691421747) (lf 8265060184905422045248) (lf 3691421747) (lf 3691421747)) (lf 103366625961301253300994070) (lf 2105597)) (node (node (lf 95117487743109) (lf 1008901983707070510) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416622761) (lf 85221681332238) (lf 12416622761) (lf 12416622761)) (lf 1843297) (lf 3440943)) (node (node (lf 14429642899) (lf 98967321215006) (lf 14429642899) (lf 14429642899)) (node (lf 1144019871287656622) (lf 1153029265336860699) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 7449976939) (lf 3473755)) (node (node (lf 100617059377319) (lf 954868685393788992) (lf 100617059377319) (lf 100617059377319)) (node (lf 130305886822541) (lf 1153051255569743960) (lf 130305886822541) (lf 130305886822541)) (lf 16577880247) (lf 92369916755996))) (node (node (node (lf 10134610055) (lf 1135019264605519939) (lf 10134610055) (lf 10134610055)) (node (lf 93091568025198314593337364) (lf 9371954907919625748556) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 104576584825608356753915930) (lf 3482023)) (node (node (lf 3154370575) (lf 1008911879311720512) (lf 3154370575) (lf 3154370575)) (node (lf 1548459) (lf 882787998591647766) (lf 1548459) (lf 1548459)) (lf 1925349) (lf 3277113)) (node (node (lf 237595) (lf 954858784151683102) (lf 237595) (lf 237595)) (node (lf 1614019) (lf 129752774836328) (lf 1614019) (lf 1614019)) (lf 15906480301) (lf 3195245)) (node (node (lf 92919873962120) (lf 7527082324569524437036) (lf 92919873962120) (lf 92919873962120)) (lf 12322920488879407054862) (lf 140753999134904) (lf 11275624478)))) (node (node (node (node (lf 1138821) (lf 105564391104576) (lf 1138821) (lf 1138821)) (node (lf 95119232770189) (lf 7822284274044454305838) (lf 95119232770189) (lf 95119232770189)) (lf 48933972369477) (lf 9445872513900345131196)) (node (node (lf 1122437) (lf 1134992877669023772) (lf 1122437) (lf 1122437)) (node (lf 93696104730989123407855638) (lf 1062934733338279944) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6241820749) (lf 3473693)) (node (node (lf 82814444134824463330082835) (lf 1134992876326076444) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8389107757) (lf 91269867831334) (lf 8389107757) (lf 8389107757)) (lf 16443613413) (lf 3211591)) (node (node (lf 6510092319) (lf 1144019866924613662) (lf 6510092319) (lf 6510092319)) (node (lf 14027382921) (lf 9076861011850404134926) (lf 14027382921) (lf 14027382921)) (lf 15973843152) (lf 3441023))) (node (node (node (lf 4630683653) (lf 1008913530458210348) (lf 4630683653) (lf 4630683653)) (node (lf 131403384938639) (lf 7527136373262611120182) (lf 131403384938639) (lf 131403384938639)) (lf 1098999269653250196) (lf 70927023841345)) (node (node (lf 42334217674763) (lf 105564391735360) (lf 42334217674763) (lf 42334217674763)) (node (lf 106115288719541) (lf 1062934733606715404) (lf 106115288719541) (lf 106115288719541)) (lf 8523620447) (lf 3211559)) (node (node (lf 14295670933) (lf 7822284264148849655836) (lf 14295670933) (lf 14295670933)) (node (lf 4228309039) (lf 882806690289319992) (lf 4228309039) (lf 4228309039)) (lf 16577847527) (lf 3391829)) (node (node (lf 99517145063557) (lf 918828893258481708) (lf 99517145063557) (lf 99517145063557)) (node (lf 59928820162573) (lf 9445669804630327558180) (lf 59928820162573) (lf 59928820162573)) (lf 16980549813) (lf 105562780491840))) (node (node (node (lf 2617319431) (lf 918839882200670272) (lf 2617319431) (lf 2617319431)) (node (lf 12282388627) (lf 8265096213702441074752) (lf 12282388627) (lf 12282388627)) (lf 999917328870719638) (lf 17249050817)) (node (node (lf 112711552868493) (lf 864790094165835828) (lf 112711552868493) (lf 112711552868493)) (node (lf 1581241) (lf 1071941932995690510) (lf 1581241) (lf 1581241)) (lf 8657838161) (lf 3178801)) (node (node (lf 963870385950048390) (lf 116559507521566) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 70922862534705) (lf 1062958374113345606) (lf 70922862534705) (lf 70922862534705)) (lf 1941613) (lf 3375457)) (node (node (lf 100617059360903) (lf 1144019869743693888) (lf 100617059360903) (lf 100617059360903)) (lf 8707854109071898132620) (lf 16577781975) (lf 878297595318222876))) (node (node (node (lf 13355901063) (lf 1008922871206674499) (lf 13355901063) (lf 13355901063)) (node (lf 134702591025317) (lf 9298167937122211463254) (lf 134702591025317) (lf 134702591025317)) (lf 2056413) (lf 3211529)) (node (node (lf 783705509597364358) (lf 1008918476381487180) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1564843) (lf 747687708499165220) (lf 1564843) (lf 1564843)) (lf 1892547) (lf 3473723)) (node (node (lf 1269907) (lf 864790088797028382) (lf 1269907) (lf 1269907)) (node (lf 1613893) (lf 1071986464089030764) (lf 1613893) (lf 1613893)) (lf 1957999) (lf 3482023)) (node (node (lf 3154485291) (lf 7822284272944942678060) (lf 3154485291) (lf 3154485291)) (lf 1712333) (lf 17181868216) (lf 94562496643102)))) (node (node (node (node (lf 1204359) (lf 123156577935456) (lf 1204359) (lf 1204359)) (node (lf 1062952877763674276) (lf 9371810776238875213870) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 64327403610133) (lf 2089087)) (node (node (lf 11342585993) (lf 98965710602270) (lf 11342585993) (lf 11342585993)) (node (lf 135802102669463) (lf 698136016963354636) (lf 135802102669463) (lf 135802102669463)) (lf 6241755165) (lf 3408159)) (node (node (lf 1220629) (lf 864783497901375516) (lf 1220629) (lf 1220629)) (node (lf 12953559197) (lf 101165472088112) (lf 12953559197) (lf 12953559197)) (lf 16443547813) (lf 3375437)) (node (node (lf 319523) (lf 1135019264605519902) (lf 319523) (lf 319523)) (node (lf 13289160840) (lf 1153003976569585686) (lf 13289160840) (lf 13289160840)) (lf 16577896691) (lf 3178881))) (node (node (node (lf 11074084997) (lf 918841538044854318) (lf 11074084997) (lf 11074084997)) (node (lf 1071961176664260750) (lf 8265060179407863906358) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 52232775720983) (lf 17249067261)) (node (node (lf 9887797112474035109892) (lf 783720902826508332) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12953526455) (lf 698139315632504846) (lf 12953526455) (lf 12953526455)) (lf 6376054815) (lf 3375405)) (node (node (lf 1237015) (lf 9371810766343270563868) (lf 1237015) (lf 1237015)) (node (lf 8523341871) (lf 891820488761327684) (lf 8523341871) (lf 8523341871)) (lf 16577781927) (lf 3408215)) (node (node (lf 125906229502117) (lf 954858789789138990) (lf 125906229502117) (lf 125906229502117)) (node (lf 100344827885064449117683724) (lf 9076861041537218084932) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 9298262528114529304756) (lf 112163273441356))) (node (node (node (lf 4764852231) (lf 1008911880586788928) (lf 4764852231) (lf 4764852231)) (node (lf 31339638579237) (lf 9298122889031309770816) (lf 31339638579237) (lf 31339638579237)) (lf 53332287348821) (lf 17248821441)) (node (node (lf 6346382602072256233604) (lf 1135006071808557108) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 516147) (lf 891797948303196180) (lf 516147) (lf 516147)) (lf 1153045214564942032) (lf 3375413)) (node (node (lf 12416360585) (lf 783720896249823262) (lf 12416360585) (lf 12416360585)) (node (lf 1153027620231151800) (lf 1062963871671484496) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15906726093) (lf 3514795)) (node (node (lf 8486285992611741450374) (lf 1135030262674980960) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7449747527) (lf 140204310323415) (lf 918820090991370268))) (node (node (node (lf 145136138895364) (lf 1135024762163740739) (lf 145136138895364) (lf 145136138895364)) (node (lf 9002857885867424759956) (lf 698136016694919176) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1826971) (lf 3326217)) (node (node (lf 95667109314694) (lf 1135030261064368224) (lf 95667109314694) (lf 95667109314694)) (node (lf 1400987) (lf 1130512369127571492) (lf 1400987) (lf 1400987)) (lf 1925283) (lf 3375425)) (node (node (lf 4093878293) (lf 1008905279020367902) (lf 4093878293) (lf 4093878293)) (node (lf 11953940561512599404548) (lf 7674584199774221926408) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 17114718443) (lf 3187075)) (node (node (lf 15772016811) (lf 9371810775139363586092) (lf 15772016811) (lf 15772016811)) (lf 1843409) (lf 1007723) (lf 112155286855710)))) (node (node (node (node (lf 1089541) (lf 819749694678155308) (lf 1089541) (lf 1089541)) (node (lf 26941189316623) (lf 9298167915131978907694) (lf 26941189316623) (lf 26941189316623)) (lf 102762974726248130400632852) (lf 141304358953151)) (node (node (lf 2885804043) (lf 116557896908830) (lf 2885804043) (lf 2885804043)) (node (lf 7010591510958326464662) (lf 747682759690207244) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14832804045) (lf 3522847)) (node (node (lf 10537312403) (lf 8264916049926136627228) (lf 10537312403) (lf 10537312403)) (node (lf 16980091061) (lf 114359611818032) (lf 16980091061) (lf 16980091061)) (lf 7986815079) (lf 3490125)) (node (node (lf 1466531) (lf 1135023662652096542) (lf 1466531) (lf 1466531)) (node (lf 614411) (lf 7674674287159932289060) (lf 614411) (lf 614411)) (lf 9224480056519836713138) (lf 13087604880))) (node (node (node (lf 13221601413) (lf 864790088998453300) (lf 13221601413) (lf 13221601413)) (node (lf 1369129474381430828) (lf 9371954895824997842998) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 47834326425623) (lf 17249067233)) (node (node (lf 112709673787531) (lf 1008900884195442732) (lf 112709673787531) (lf 112709673787531)) (node (lf 106115288703145) (lf 882790748645785614) (lf 106115288703145) (lf 106115288703145)) (lf 15101321431) (lf 3506477)) (node (node (lf 10256632915856606773254) (lf 9371954881531346681884) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 17114341567) (lf 107762542116932) (lf 17114341567) (lf 17114341567)) (lf 197919140266084) (lf 3277145)) (node (node (lf 1368103) (lf 864791195288076342) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 9445795929609149972560) (lf 112713566560397) (lf 112713566560397)) (lf 13798732086116386390102) (lf 123158389719136))) (node (node (node (lf 9597689991) (lf 1144019866924638272) (lf 9597689991) (lf 9597689991)) (node (lf 31339638464533) (lf 9372081002112122585152) (lf 31339638464533) (lf 31339638464533)) (lf 778333) (lf 3219847)) (node (node (lf 7527046286980775231620) (lf 1135007171320184886) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1007667) (lf 1071941933398343700) (lf 1007667) (lf 1007667)) (lf 942181) (lf 3359031)) (node (node (lf 101165137297544) (lf 1008900880973791262) (lf 101165137297544) (lf 101165137297544)) (node (lf 565315) (lf 129752774836312) (lf 565315) (lf 565315)) (lf 15906676941) (lf 3228009)) (node (node (lf 101716168335497) (lf 7527055302971760164908) (lf 101716168335497) (lf 101716168335497)) (lf 6375923727) (lf 16577896633) (lf 1008895937198424092))) (node (node (node (lf 17716813828) (lf 1144052852273938499) (lf 17716813828) (lf 17716813828)) (node (lf 31339772698647) (lf 747682759421771784) (lf 31339772698647) (lf 31339772698647)) (lf 2056395) (lf 3358995)) (node (node (lf 79724123619464) (lf 774704900767727644) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362575925) (lf 90170356203556) (lf 4362575925) (lf 4362575925)) (lf 7852597349) (lf 3547567)) (node (node (lf 990878240020267148) (lf 963870381587218462) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412670172895966150788) (lf 828739301008605196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 17114718383) (lf 3416479)) (node (node (lf 26941055082509) (lf 8265105209906579554348) (lf 26941055082509) (lf 26941055082509)) (lf 1728595) (lf 2056427) (lf 123156241842206))))))
set_option maxRecDepth 524288 in
private def p21120 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c4429b876d0d0e050c13e809903b131c65d18b7700c62e9c5d28521179a0a745d68c990e261d343b18542984b1174600c4cd18e1137e2a484fa855b00bc0708c0119150a760cd829d184909ee1b0827a85071484141844309be0ab2387c65d0e1d07560cd82950a6e0752653c19b194d33363a8872f8efe1cba645c35f0a02322a665c36119950de61af8378838b065c0e241db80da066c14e81da96ef33345bb4ccf8dea19dc0004ccd80022e9c33b86f50eca333426e8544999b150c5d34ca589be329265bc04d197a32dc0a146e78b821d843b686e71949332e21d8382991f065c6474cc98a463272663c06b183533162808cc38a3a14fa660c7630ceb1d3433a8000997f13fc6394ca78a6e329a65ec02300f532ee6008c728a7b14f433b41438216050a3b3c7790ecd19f63bb867c992b080c28283b1192932e607b821d04811ba63c586e905c132de343876d0ce532d619f864306b132760cb8c9c84f7110c141827a996709fc64f4cb18336303a217c5d3054910b6216846b085d01f602e807c995f128c0bf46cf85e608c2356c6cf0d590f16017841502160de40a187010eee1a1203ecc99078a065c03e4c958a8e154a277c4ef09e20072144c3610512321c64f83c5992a1c4a1dfc3c5077e120a656c4cd08b532ae2e184fa871310c41c44ca9833607623b8c7770ee10a062e9838880ff1dcc03b407d8a560a02000c07d000201fa653c29503b132961a682ac994707dc17d47738ee61c0a650c0270ebd327e0cb852d038931460cb827f18a201f264ec21f0385326e1178ba899330d8429484390705325e29e86b4992b1d343594c9389fa1502648c52f0bb613cc2c24c8f8442070a3afc35f0a12104c1bc44558ebe090a229c45308e61152646c5970a2a13ea645c41506f109ee643827b028532261448c7e8a7b1bd43b2853c84f709ec3884c878a52110c1c14c8598e60144641c76300f60a9e3a68674854b0a9417682a6990300cc07c8c648283014c0c38140805b06540164c7f832e31e263ec197038631ee627807a98f3148c02c81c484f71db4343427984f60b9413c4c0f80e2303a63bc129094610aa4edcc770c6618c44ed4c7793ae18bc4ec446f88de11a41a186248cb7173432d4c6b87ee31aa63ac7830d7b1dbc35e46c18dfe1b02639c5210a8131c62ee8bae98df07bc1154c6d8a3206f214fc341053d31ae32884d898d31c643bf872497b708ac2f98bda834b0654014820503491aae2908541032a081401486aa98cf194c1ad4c658146036a631c19b03b714dc0ed44db8caa1362166c2cd06b5136626d846909b11e563ca86f385c21bfc3794c61851e317e3c786e38eea1b8a62ec3670a2a0dfc2518425179d060e0b6818298b705c40b680d898b3028c0784c57833a07cc00e42818502071262ac33d06a9314e0cd853309f531460e28c4f97c219b2626c0790d4b1a943b9c7790cdd1d7e3af86d38ee61b4a625c53f038631265f0875a8d9f1ddc3674c478e1a1ddc3364c458836310e3c087318eea1cc2620c32906a51816182860486ef0d7c1bb4c3f8eee1c3261ec47109020f2a61dc195034918162f886049873061c44846038be2180a32fc35f0a020dda016c25f0a0600b40d340e18a02150206ec39d09120ed2007c0dd001e03822ecc5fb09861764312446187de16521dec30f0aa218221dbc3b708c20ef2309c4a50c250d762fc86110c26165c28784fa86b70d74171835a8cbb002c32f865c8a6b01bc29a4c378bf6170c31284730b3d30163c4874e800f001c0008c048a6b0da42258535071130d61a286288dcb140c0d24661857a17b232dc3430c45170628e854289bf1b94373865b0cc21dc43b085c109be1502619c6610e7e1162314c5fb0c5130c61b38199008a0072617cc2d0a811a063bc868095a32b445678482985b30ac3ae47098e9a1c22615c7790d4930a621884588d571d940d286658cca1aaa055c1710155301622c8c0506f1309e3b6873e97bf199c34d472797be1c9a612c53703b1308e0cd81da97a312745e84c2186420602391c7230f161d3a096c123025a00720c0c4a30301307e24f8428983b049400e4c1b86d20e22605c16d181530660cd853903b5305e382867b8ee619ea604c16d181130563c587228ed31dcc3b44c138bf2184a608c7790e05303e29c81d88e6b1e2c39a46678cce1c9a35cc77f0d71303639a878b0ef51ce63ab873897fb05b45fe4c0b894e302618b8182980f1c243a686a8980b1c0c3bc873c97a7129c5e94bfd89522ff2311c5fb0c45300e2a08c018e061de43ae4bff82e203c25fec32503052fee36d87750f012fe60f8823297ef1e243bd42c185822f5211dc2f304752fd60ce819f05f52fce0f88218893317c424c4be7864e2f9a345c77f0d152fc65f583528db31dfc36c4449880211225f7c24917db07c418d82fa97d71df437c4be9863a049c5e74be7848e0a3a5f2c2b902c1126624c860697c704bc0b14be18eee1ab2079c0f3002a03d237ec79506a619ae33586fc8d9b19ac3664bdb97b6186a5efc76f0f212f760a4816097b71e44364c76f0d911b0e3c586c297b3044400e477d8efe1df234ac78b0d292f5e3c9869d8eae1a723c4c78b0f110afe15f8bd586260d525e9c16d01aa2f4619081828cd319a4348418182da04a40c04bcf82da06025e6c09902c5) (ReplayFast.packedGroup 6 0x330429f4b9387460dda5c8c501171f320c29f4b8586f20ddc247840117030ee4306849896ef07fc1204afb8a4e323a57cc5270cfd22ce293802111652bde12482a28eab10543aa48b3844a31f2442cc4f03851e2e29c81d68eff30bc3bcc02903fe30ea3bbc7310a751dd628b81ba8edf30b42a1475980621d640d3476d88d211423b2c14702291d860ca875998561d746394375812a0dd23a6c17511091c7e20a837886eb1d345dc8375178a2f2c290809902a22e4c1568bb707222ef4265871e8eaf07fc3aa474d86ea2f141c68bb71796150c3ae8c110d0e05445c9437586ea2e3c3a68b9886eb0dd45c0805f18b11d562868c3b180e0de21bac0ad01321d545dc838d071e2edc5de8375075a22c23aacbc5173202641c0843b08a622ca3a6c09918711d2e28c81ba8e9314640dc471198661c42387c3610e1e152a3a3c503185d1d16093831d094e2f3a375c5030a810f4e29186ea879b1b841474375879a11b41e9402f805e0dd23a1c22f0a66308a349c22f0d251c76280871c8a97016c6654211856a0d520fcc2110a9607e23a0c20d0e7f1af4205473d849209ca0fbc1f709f51096212817883f302940fc471f812a1c7a39dc505013a00ac10180b9182e0dda1bac41506e91ca61a182fa8e3f31ac45a471d98061b6a38cc53118351bae37586e48e271d742a1470d8a9219e2383c7630a851b6e01586da8a1314241bc47038a02076237fc317179d1bd6253817e8de313741bb4545885211e41e545438a8a13742a146ef874202aa376caf515ee120a375cc4901c11b9e0708501005e1d7460883788dcb015466446df8a46070a36dc3ad0cbd1ad62f785970bd91a7e05d801c8cab19541ad46938a66075a348c50118e5076629181d88d0b148c2a146838096332233fc04f193919e61b38c8c85130174144467786c2321a331c05d196506560ca86e4877b17c41de40dd87da0372305c5f10c15068e0ca81a2834f06540d3417b82ce05ea1bac35f06e919661558be6831305a40c441c1832e07021c1c3610705070e0cb81c28c3b17cc30e46198be61862303c5f10c0d18262f886088c3717cc30d46278dfe1a7a312c6ff0d2511563ab84548c431d5c3aa46158eae1ca2309c7570e3d184637a867687131d341c4460f8e9a1c4a306c76f0e3917663ba86da886f1dfc21b43c58efe0f122e0c77f0e3111663c58458821f1e2c087459f8f161b7a2a6c7790cf1002e3bb800a89c71d6427144678e96119a29dc74508cd12663a3846688b31d0423344558e92119a21bc74308cd0b8637882e0886b1bb4170440b8dde0b821e2c6eb05c1043e33f810e8017196400543898cc6002a1bfc16d195d0d3602e8c9e853b066463641a58a0e0692143c5f90c250a0e0b68bd0822b05bc08a42818bfa167a0fcc19d03f109fe2fd862084c317ec31242538bf6189a0ebc19b03ad05f60b6817c82ff05b40bf418582da06120dec199037906ee0cc81ba837306640dc417986ce0dfa0bbc5ff0a9905062fc8610827f17e4307411d8bf21832085c19f04a503d61b6840a813717e430a407d86221262030c06d0539015e1a185d880a701c460c400780a62e8c03e805d1736001c5bb8155173e2e9c02b8b8500c2025407a821d045e2ea45ce85c1069a1152029cb77000e05445bb8ba500a62e6c29c8ba7071a2e841b4800700c22e4420a86870e061de439e838880a72ddc5d2838d17422e9c291800716ee05441568b90800f04745ca810b00b62e8c5bb809b00a62e1429c8b9d000e2e7c031819b0132116464d81d6823b2e54085805b17462ddc04d827d013232c2085c27f000f2e945d38b950216026c5bb805b17460a0c5d6843d0a3e0e345d08501000e14ec209876117561db439f82608217026c5bb81df033601f4607827d05062eb45ca843d174e055c5c883c50d21026e5ca8b9b01360a0204fc5010a4614fa04dcba700b201f45bb838d17420d7c5d28065032e2bec57c8157012a2e4408584150d0e00bc38087070eee1db432c86850d06002c08e809b02f205dc04f80f1170902860328c1a813f01640c381410142027c09f8437086a0a14143841788ce0b8420b8748878b0d7c28083c485032e545cd805904ff2e5403e8b77174e2e7c1408b9b032e148c13f8c790d6a1bd43b280e10d230e345d04281974e2e7c5ce807d0a72066c5d28b9516ee0264607827d05022eb428f843d19490a065bb806506d20a0222cc6e7174d0e261c484588d0f00bc64545e38a3e325c644445d86822fba22dc69105c2105e3ab86f08507018c0ef8ca684f71bd435a407d96ee01f45d28ba302a22e5421d8ba70a420d841c1870d0eee1cec22d84cd175e1c4c3a6876302ae2e7c5ce8ba7069a32fc1418bab0bba2eb205bc175016d01f65d18ba500fa2e4413d8bad0bc2177c5d78bab082e2e9c29085430ec21db439f84cd08b909ee21c8c990e1a1ddc39d8459082e2eac130c5e3195a2eba0ecc1970442312a0a1c4c3186901f65d1814317362e9c5cf8ba500fa2eb4290836103b20e0c389870d0e9a1ddc3b1873b197e116c6008baa83b32ddc5cf8b91179a07645d5827904c2025445641d9974e14842a18ba50ec21db439f8b7700fa2eb404a8c25174a01f45d684570bba136445a414397462e9c5cf8ba5172214841b08b770336018c6388b95021610ec13d8383175a)) (q (ReplayFast.packedGroup 6 0x13ac3f887cb101206f415fc2bf0316208a278c16f02e213c400e81e7101120960b78171104a209c00e43ab9a960ebc1d58aa49a972aa41d88b3a9a932ffc6a3c16f02e235166a2801d012620226a2c093100d197617b816f05e205c41188d3b103600743f6865d1049206e41387f10cbb039c55f83b1152d06ce17482f704321d840b7817106ce00740d9880689f30e44278c1e7100d03f607e8bfe87530ba417b82190ec205bc0b88aaf075200740cc8b0103fe201c17482f7043206ce27b84f109f205bc0b887a1012e06ca1f3c38d03cd0ea617482f704321d84557856f16ce2c441b48b4f00ba14b41b38b43005629cc17b816502da0bc4280865d0e12183c1bc83770db60e0c24783a9080212cc21b872507ce038c10f82310f9e02d440d465d8a5a19726a1c0fd01dd1d860b78171033600741b3836909d61d845578b43169e00ac6a18b01037207745478b6700a214845c84d4386ce2d0c01581ff1a832d9c3d28369169e065440486a9012e0a9c5478d3f80a201e23b0c47109020d9c1e88369177a080428388271a7e2a9455380310ec22ab269fc36700520ec45a0820106d20d9c59b85070ec12ef6275836906ce2ef4101882707620ebc59d83fb0f492ef65528aa7153a14140dc81dd14ea2ef45564d3d95622abc27e82e905ee0864550816f05e205c454f8233044234ec1008a9d033200741b48aa703b301740ec4d3b82de05c440d8819003932661008a9c972b00dc5ca8a748e230fec5ff443988721c4464c455f838e0ae40f541b383ce066400e81b309f5155e2ab855f09f50db61b68369089d34e63238325095234ac60985a51a6506760ce819b046134de5fe803b1a0d34d61388d1e86d70d9c1b583c899d312246744d338aba155427d4c5d97fa12a41928bcf007605e462e855d013534c619b857517b511e623c847508a134be25784b1131d34b6443818d113534ae192814099e312a46784d2981da041a683c4a91a0d349e09382789a2f0c0411e8d169a4b12a419286470281348e04981089a4312a419286471825347e28b81bc9a1712a46854d1d8b9617b20e6c2b9039a078a68dc3450473172c2618260846b08e417782349a3304a41bf4cfd863a33f21dec4890c420ef268bc1ef0415345620084589a1f15fc6874d13825210a2207c40f08b134460a581609a1f0d141294d0d893a2fa2685c1271a0d34260668bfc9a0f0c945e74287864a2ff41e182868ca303340bf44d58ca2135234dc60d0d353416056817c822b047c20481149a070b3c1abc64b06ad329618c8c1297af12f419c85bb17ad0c4e1898ca499cb33943c04d01867212f430d44c18982135267fc33f0c760d5a67ec12702f91b3628981b8845708ac36683e6867b0cf41604bd7827a18745eb8188994b0b0c1ab44358b9a0982205c33102d210d420586e30d92329267dc11702f933e628b8513013533de0668c0a99eb158c1434cf38aa212543054cf1864a304a673c49507790b66192818085af0c0467386f906a60b6416b820b04ce176435d4ce78d721b6467341fd85b607f41324c1d8b462fea088c09305a2058407f81630222019c0758c1c99df18f42bf865a99db0d4c16b826699d7024c16881ec99d30e741dc4ce784160b6c1334ce58e62107a671c1cf053d15662b0855909f5021e043810899c30cb430c4cdf8ca631b266ec3ed09a1336e18585a30c0d3366325835a99af0c84065817d023e0494040809318ae327a063c06f02c102f606380bc89370c8c24d4cd5835209ca05ec0bd00390e961d2841a99a711543c24cd18c260eca62fcc5f0c3133261ce83b2995b12741418bcf0076030408f801c97f70c2c5fd86068937126c6564cbd8ef630541f34cb38afe0d141198069046d32be2028114995b19346434c9f8196327a652c28b030e089a64fc17d043208540928c9e990712ec6414c9f8a2606ea64dc12704ed30e618a8c38992f194c6444655859e1952647c39d07cd323604181ec99130b3c1ad4c878aca304a310c7850c421342641c0e703112f7e5ef83e684230cec1084c7998ea08223cac5f30b76091c3ca4c7389720e743934c718aea186a5fdcbfb04cd1c9e30d872707cd191619f864506b131b6161835a989f16bc0a04c4b88aa1e4a624c7310835311e2d681408f2b1e5430e4c39867a0d6261ac5bb0c3130ce183848f016a1cae08c817a8d9b1b3439547398e721e4a309c6130f0930b6065818297ab0cec1578bd4984b12740c14c1986760ad41ab4c17809e14b4607c07b188e0e0a601c50d0ef11a96352800097b3019c5ec4c01989a1de25f7c11302151d0e0348742838b140c012866f0cda30ac5f08195034e1b7c18381ef03892f9e0128c4d16f92f4611780f6838b148c02786df038a091c1978bcb84561b2420546eb8a461baa5e2c0790ee70a9c3b18c728a13008c65e87731915106620c8508977b009c642465d8ec614fa1cfcc11009e065c01385010cba0de41bb839f091e0f9c5dcc66709311a4e0348692976f1ba435b820a975f008c38f4bad807a06e20d1c25f03452eae17d85998b32042a5d4c0410a2e09c40dd4ba78e6e11125bec5030ef1146628c804502f10dd65e5837516fa2e96383800097471c1c03c4ba18da60902383c2a70e0d1dfe281851d0efd2e7e29e8b9d80422e6e02580789733008428e8b8e972b) (q (ReplayFast.packedGroup 6 0x14245af43ab96ce300c35482a7173a01e43bf8acd009e2dbc1f3822f162106ce022803916022a3c0008aaf0cde30ac5be8b6681df02c417482f70432120423880ef0366080c1fc803907a2022c29e85270a0e0eac45e4507871e2d042838b368a7b080c1d888bc8a0f141c35544fd813a02e21fcc0b101de06cc27e848108e214f41b783b107a20fe229ec527150a141c1c58a8d0d562a1a1fcc0b101de0ba417b8219036613f410183f901fe22f21fcc95b02da24740b880f107f206344fd44fd84060ba417b8219090211c41e78a89075f0ebc29e41b3803e29d401c8037006a2a943518a9d15322ab40ca86a90e12322c55540ef8162007c0778aad09fa162c3b781b28b17007c0b78171186201045528a991556322c112cccf0e1506ce3518c3b153903be07780b1003e0ba417b82190b16089402881b30d5a2b2c1f3822f161e14b432e46ad80a213f45e241b380a2007c35681b31682011457f8c4d03491ab627e8521173d089600f86ad04062d34112866f0da2090410e83e717362b0a112c4fd090205bc23b847108fa05c46088c2b034a1bb46188225166d1ab6240847107160f44356871104062afc1d883fb11791ab60d98b410ceb1c1c5ce458b840602c400f858b075e0eac5aa8045000e2df435386a90da60a9c120821d07ce2e6c562458b890211c41e7820300ea0ba417b82190a79154e02785230cb914f608488bc8a4b05b448e847108fa046421489f880ff01fc1bb420182e22f420d9c3b10e7503be17b80ef043a02c417482190366007c100853d14ea00e401b8aa50d462a7428285248a8f30ac368453d840609043688767185632540d285278a4e011401c8a7c8a4f2a1401b8af2840312042388ab11522080c01c83d1168a0ec44d78089117906ce077821d03660802292cc3b057f2e8435341b381de02c4020821d02e205bc61880010cde19c460886d30482080c5528a990a0a06ca100c6a3048219d436a40ef8162080435182bf01de149c53e853d0a4a2bba29ec20101de149c53e82e905ee086405882bf0d46007c2a385531846007c53e81ed15fe0a4c570804d00f2147427e853c8aa7146c29c8af515fe014427e8b8e8a8f05c44d5822301ee2ae2293c5470162080415f86a3034a1a9c3b486d30a4e325407781710aa603dc55f45538d4602c4021817101ee0ba417b821902da2adc07f874c8a8f02c410082bf0d462a74283801f187630ac3ae8cc3155903be0588201057e1a8c0778a9d0a0e00e42a3801f18761a9c3b486d30aa60eac2c58527152d162e0b88d4281df11c424080b100720f4417482f70432080415f85470d4605c40778507034a1a9c3b486d3192a154c1d585271a862afa293c223048103be01c817115e60ec44ef89af044602240778ab8857f2c0c2838ab1003e069435482a70e120afc01c8a91090211dc238847d02e22e6c07b8ad0857f2ac400f8b45044b0ec41bb420181620ba417b8219090205bc0b6847102e230c402083d104022d145588adf0762080c0ba891c840302c401b817102de30c400f8201044a0afc54245258442149c02783fd84821ab40e142bf82e205bc6188b410a3a330464942258762141464a876b0e120dda100c17102de30c45528505155a14745ca41b3975e2aaa058c2e905ee0864240816f08e205c40d980b10332068461883a90b1600741e88201044a080c5de8d3d155908961b4847109020f4417b816d05e22abc5b78b43169e08941198b11044220dc05a87ce844b149401581dd151e2d9c0288b9084030ba417b8219016205c40b78199003a13ac0de83a902da0bc43f882bf0f9502c60d982e905ee08640b782f102e2089410086a3104a1d84119819b003a0d9c05883ab02da1f2c3f887a507fa063441740b18d4605b43e58aaf160202c46a047618d4605bc0b88d3b0ec21fb45b78b01044200a4588819b1a8200723f6cd3b02e203dc0b7817109f2066c00e836710351d8669d81711562088c07b8a968d471a8c64c8aae840308940d982e905ee0864240816f05e211c40b883d106ce00740cd823307ce13e469d86a304022aba351c1ff04062c0227cc4f90446087c58944f9890211dc238847d1576088456843e782e203da112c1b305d20bdc10c848102de0bc42388171164a2a845938af109f208141e88367003a066c1198b051a76089407b8abc83670ba417b8219090205bc238817103662c94550858b15e2081427c83d106ce00740cd87ed160a201c1f381a5163a1a8c296805d17c2070c10e80f701ce2af227ccaf1040a05bc0b88825075e0ec458f8b1b06ce00740cd84f88b172a8459282e905ee0864240816f08e205c40cc8c31075200741e88b1b06d20ec4282802b163a1edc1bb80970e162a043088d3e89e32c1c10f8abe84032a7c54b8a9d043e080469d43a982de05c427841b387520ba417b82190ec205bc0b881b30402080c54e8199186200741b484eb154e06e42c58aa907b22a5c5ff80970729162e1018369154e05c40b78201153a30c4552847109020f4454f82f705e2208c1188a970b16087c2a888369047017429680fd14ea2026013865c8b172a7c17b82e905e211c41188a97043e162c609883c8cbb05c407b821d18f913c60dc819909d600720d9c2e905ee08643b083a9036611c424083d10cba05bc0b682f102e235242788199003a) (ReplayFast.packedGroup 6 0xbdc240847106ce0f2c02c802905e209f2149c059005e00a424082f702de0bc42388171033230c401b83cb003a055c0ba827d8462078413e829307b22aea149c52d043e2afc38e8aca84fb20dc1d6824387b22afa0f0c3d9152d05d6017809517fd055e1b4802f05d205b41788aa7166e0eb43ec87f902ea062c56b885102ae0d5202cc059005e00140b7816d05e205c40f081990a2600dc00e809703761f243f5818b058220420f0caa9005e00a417b816f05d205c410a800703fe35140b6803501122b640ba8912816f161c120824316b607ec0ff834f000e2cc401b81e1075101665ff8b0b155200bc01482f702de0ba4178817104622b1410f87a90f4e007401b8215000e07fc45b405384fa2a9a017c02900b200bc02980b684fb0f5c55841a3968a2afc3498b0682ab0f5c5a240b782de05c4556815503fe02da0aacaad151a2d545a6816f02e2055405bc0b715fd05560aa8051004205c41eb807918022da433784dd0a9a13f4565865d01ee08bc587415580a200840b78171075a2d046188aff03fe01e433886d307b232e4565405380b200a40b7817106d205540cd801d003e2ab454684391862010c57f8adb03fe2d74000866f0ce230ac36981a304822ccc10e805304fa0a4c14a8ae916da10f465b4439805e0e6a1d8c5a502810eae2d2828087072ddc5794155805e016401482f702de0ba40b88aad151a2d545878021009e05545a08c31042a2bfc0f381ff1152040c60084dd0cb905560278021075a01e4337866d18222f841bb84dd0cfe070c0aa8aca840300841d8402f80b200a41008aad16d22a340108383005e0eac587804f076331ec57d43ab86d205bc0b8819b003a010c0208b4115fe1a94601402f870601645468201005d06ae07f88aa805f2b6c238847d071610a40148aad07162d045ae841507562bfc0b680010cde19cc6088c27005e06ac05a83fb111506ae0b8816f06d2066400e8b5d16d200a41d883e71596088c4f081ab136d0ec617b82f1046614e46148c1a875700843ab438380b2080417b82f1169a0e0c3888236870701641008b6902e20f8407b8aca869b27cc48d818d12b10a5e1f88bfe840b0acc13b42018b1200120dac0411a6906ce5f0867f1595055610e83e6816f30c41ca4059816e00a402c8155155605bc0b881b315fa30c41cd41b397ce1dfc027804b16c22c341008ac6835f13cc2b64155800a162401480b700b205bc0b88aab16c214743bf8afd18622cfc66080e0816f2a2c02cc02902de05c402c8ba514ea2a146188a7d0ede2df202cc0590051027e04f85330a5e2c5204fcb750a6e2c4a03fc05107050166280816f02da01642a082ad0eba1d8c6088c2b054e000453a8a790056300c1bc875f14fa1034549804100ef09c409a40598e26148c290816f02e2304461586870a861d8c153800114ea2a1c53f8a791806066c53e804106d20072026c54918a500a60028aa116462c840268b1700522a0401080010cde0a9c6088c2b0ec601641b3836916361a4458e405980b22c6c280875f013e03840d28b29160a146c28e8b2b0a1e165c0cd84df164d01660b78171186202dc578801d0a06066c2a08523160900a65918b21009a2a8417b82e900b206640cd821515e22c140f280290a06148c03f8541100e1d743ad80b5182201dc1bb8b1d071a2c6a02cc16f02e2025404780990f3e0072026cb2116462a840b7816d02e206bc0d98b2b02aa2b9402c804d02ae026456a817500fe00741b487dd08762c7203fc16d0f8d01365918b21035e2a840d98b2b02aa2b940b781711502013403f81b5003901fe1b38369072d01665508b23164206bc0d98b2b02aa2b940b7847708fa05c41b6844f003a066c58280591646066c5828523036a0e341c7807e836b2c8c0cd8b050a4606645788aa100522a040f3865d01fe1e720aac16f02aa0a5c540814f004210c42258b1d0a42014460741b382de05b423b847d02e216e40d9815502a62b540ba82bd029e11341b4801d0332066c0f387c683672c8c0b7817115ca06cc00e819903362bc458285030bc506ce1b3836916362c741cb805b0872055c20a8ad4835f2c8459181b5160a081459581af03660692102c2d1194d06d629181af0a8206ce3ae876318220a9c0d98001150106ce01c803516361a1c56a41af8a02140c58d804515e1069628f854081df06d410a40b7808a010c578802d15a902c605a879d07e2204a03fcb1f15421c7458d407783362c1402e852d02de2f8461f854b07062b94218814f04fa0d32023c16f02e213ba002c0b101de2c945508005163600e4540804515e21a940d2400581de2a8459280b10a0a0ec4023820515e2010456a80371502007c1bb87050e1619ec3088077000a02da023c47109020dbc1e880ef15422c941d880b105d20bdc10c8047008201fc4f381af135d01fe56a836f0a49011e238848106de0f440778aa1164a0ec4058801f05d20bdc10c81b31502011c03f83b103da26ba03fc3b10a0a054c572804d00fd06ce0b6891d006a05d456a40ef8162007c07781b316860eac5478037006a1a8c5808add0eaa2d7a1fcc3ad11790eae07780b103662d0c557801f07562c040208add16ce0fe4293850716dd149e1f3822f0aa62c42283c51d0dce10545af43f981de02c40d98b43003e2abc1d58b0100822d9c56e8acd0096)))) (q (q (ReplayFast.packedGroup 6 0x62c4a8402d82da022c0b6802c816f2d445768b13005e2d82058c0710f15024635e86fa8117022c440818f1119022e0c8818b114501660b68891110601642c3847708e2135a02cc18d116900e65888aeb169e2cd42968c50803300a401c8a7700d62a1c0348a7f0a5a019c53d8a7515020064546805904422a440488a8905121c7454a8a850a5e02c42a48679152613fc29f875b187e022a058c09115122a0453a848105ee0ba42388219151e0f3c10183ae812300a401c8a7714ea016410e808987f603ca02cca7700d22a045468059011207aa045c54b1515022653b805900d229fc024806b150e14b40e186b10da6022c54786af18562df453e8513001a02240fd82c50379022653b806914fe01240358a870a5a0ff202cc06914fe01240358a870a5a070c35886d301162a3c006816d00b208fc04480ed1122062c441408982da25140c58914807300a401c8a8700de29ec540807114fe087c17880e305ee08c4044408b8406090201cc039151501660fd80588113038c07f8187112900e6071802901fe0224036803914fd02261c0847708fa29ec22781870876228202cc1ff0d9a29f201cc029150214b40248c9d17c21d6c3428a8c805f10ec60b4029805e0264014402d9a5a239a014c02d005e00a417b82e90072066410a880700b207fc07e819b153e0bc40ce8a97043e202a02cc16d0f8e06640588a9c807300bc047816f02e200e400e4047887621b201cc02d07f61e7a016c02d16aa00bc01c819b02de05c402c8047006e007404a879e808f00b455480290072011c02c853303ae08740178005000e2df435386d3016d0166017803903360a540168b3b0a022aa401482f702de0ba40b881df03ba08540ba80070ef230ac3ae8059003a0da43488b4880b3001c59882e905ea00d40448ad904e6097c45c402d805e00e40cd8295005205bc0b8802d00b207740aa808b16822bfc1d6802b03fe143461d8c0706ed022e240847708e211f404586db0e3a1c2c290866516fa1bb2045cb3715e614843a38b7c80b3022c01c80470ade00bc0cd8295037e016459b83d9034501660b8816f0072066c02c801d008e1a4c016848108e200bc14a83cb075a04143db405980721204238802f03360a541e5802d05ee0ba402c408b80721204238802f03360a541e5802d05ee05bc174817106d2007402cc037042a014e0b68194805b2ab401c8047005a1a4c54b802f033605bc0b88053006e0162029c19b152e05bc0b8805300b300741b483d9154d014e0cd8295154a00d454c8053194e2ad428f829280a700d454c8a9d05d20bd4551827304be022c456402d805e00e40cd8295154a077c0ee8aad15462a7404880310a0205bc0b68171003a0da455385210a7e1d746088c2b06f2069c016840d04aa04d454c4047805e00e40cd829502de05b402381df03ba014c54e8aad15622a9455180310a0633143ae8c1118560de40d3802d081a095454c80350269014e014802f0072066c14a804703ba014c0ab81bb03c201620ddc481005200bc01c847103360a541e5804705d20bdc0ee821500a6055c002834f0485055e0cd816f02e205561b480910039014e5548b3b16b22d540038c030a3a14046174047805e00e40cd802902de05c40ab804715522d5402983690f16007410e8037000e0afc5be4053808e2d64017817116920f84562809501e1011e017803903360a54002816f02e20b0428980370376011c00e8ca906d22f541aa8155075a014a0aac36902a90d562408471079605b43ec87f903162142160c029005e00e40ab848108e2066c14a83cb000a0bdc1748215048600d41aa878b043a0b041ac8b4115e60e0c2a38b7c85830b045524355890211c41e5834f80a60d640aac155166d090e0b78171003a209427584f50ada164c1f6864d105d055e0fd824302ae05d2121c0370751055e0cd829502ae05bc0b8824300b20da400e8035058207fc57f8b030a3a1c72160caad15622a6428e82938dce105455542438702014c0f0c1ff07ae2c0a0bacaa903fe001a0abc2c11549038615e814d0ba60a8a01cc17500710166240847708e211f455381ff0dd900e617482f70526085402c802f0052090c070815703fe07845be86a90e1200e436d84f0807300e414a8d470f410786565821f161d055e577821f15710386014824305e20bdc11880e105d20a4c10a802f02da055c40c87cd03fe02d457a8835071a30f20abc05905e20bdc11880e1005e12040b7847102e20a541e5815703c2007214ac16f02e20d9c01c801c84870bc417b823101c200bc0148aa7153e2a5c10f824284fb18dc0a0424386d205bc0b881e104fa00720f0c08b012222aa070c05902ea078417b8175090203841748293042a0164017802908e20d541e58243075a0d3c14a81ff06b3022c1fc434f869e20921aac2f105ee08c40b781710072011c00e84f704fa13e42c2835505d2025c3d0823d196a1eb21aac807069f07fc14ac3d9157109f63d3809710150656048808b110622c405a88a881c30ba414980590052001423b82f108e20d9c13e8aa5153e2a7402e852d00620f5c5588587155a03843ae875b182230ac5f0865f032a070c11e83ed06b2135c42d427d84fa0ba417b8293042a120423883670796004c02c802f005205c40788d49052a0b060ff8af2852b0eb404b881484fb) (ReplayFast.packedGroup 6 0xe402f80670092148c017802115422a9c54d80591562076462884ff1546177c559402f8052019c02480790cda2f8436f806504422c74572802f16410196014806900ce02da02fc02900922c8c5568b0f04022da202ec0050b1200e403a839880b32a6c54f8289156900d601c8035169a2b0c33a8aa6806b00d4002805900422a5c1f083d9156216245544059805201245d14035959600d400240538e1a2daa023c589000900e6014806b00e2012400280390b120e2c0238b27160a2af44598aa0808f011c5678acb15761c0c55f4047800219b41538be10ec6011c3418af916d1011e5878b13198a2c1a01cc075005201c401c81eb00d6040c23b847109a60b2c0164039808e2a84014806b157a01c4582804900ea22cc01c8b26808f00a4178806b05ee01c41188075007213e40d54039805201ac00285890206016201ac3e107b22da42c48b54802700f4009403187b22a1a011c14d02b9004e28982130371003e0b681710052316c2b380d6801700340198028800b002c5ab8005151e0e3c5a78b67001e2d0c0098b010a1a32ec0058b57000a2a3c1c78b4f16ce2d7c0078b4300262c04286803102de05b41bc871f081a2b7401a813504aa1d62002c005169e01440078b4300262c04018807900262c045b38005169e003c5a1850d0ee500160078b4300262c04018800500f6004c5808b6716be01d40078b430a1a19bc1538c110ec632840d28b7116e614d42ef8160800b008c56e83690092013c588804b00760012011c01316022d7c0078b430a1a00c4112871e8027004c006803d0009004e5b38199001e2d0c0058b5702de11dc238847d02e2004c547838f16be2d3c0118b71084e104c01c808502a20074575836d008d00e60058b5700262a3c5af800f16860e3c5a785210071008e0058b5700262a3c1c78b4f0a422d7c0078b43004600e61568adc804702645d44013801e2d0c280819902de05b40b8802700262d3c1b4801d16be01242848add00f619bc60883791942103403b8b70802714840078b430a02004c5cf80ad001e01442908b43004e0d7c0058a7302ca2b3403c80290cde19b4153806700d22f8461f876315d62c4403f8cc518fe10fc259813b073d004e028800f1686009c0058b5702da05c45578023159a03ec06c8297074601a41bb80f316221c0410e80128047003c5a1800b14e60594028802700f219bc33683df07ba304461f8b8500fd003e0058b5705ee05bc174816d02e20e2c1c88b67169e2d7c547852100462abc1e0800f007e037c07d8acd164a085c61880010cda2f8461f86e50a962c440368aea8047002c5ab8391151e2d7c0118b0102e205bc618802107162d3c0288b670a4201ec3368be1187e152c575806700da2b3458886e51649008e0058b5707222a3c0108b670a060e2c6428b4e80272f840e1400f807e0f0462d400b80262b340748039071a004c011800b155e0fac17b82e9042e041c007404b82de05c40cd8071003900e601183eb08e212041e4801300162abc01c810705ee0ba40b681710066085c06f403987d611c424083c91686004c56680231602002c557800f18b607ec0198a8f009600ae2868031189a30ea009c02300162abc1f582f702de0ba40b882170026003c07c8a8f007201ac029801d03362c440278023160200940154053807201ac0118b0100162abc1f582f705d2085c00780f9151e009401f8b4300020a9c3b18b670a4e33145b740398046002c55783eb05ee0ba410b800f01f2004c0b78171169e00e4588819b00d2007401f83948073002c55783eb05ee008c1748217001e03e45478b01004a0174015c079054e1d8c3758b66801f12040b6847102e2003c06b803f0791004e0b6847102e2004c1b580de8047002c55783eb090205bc2388171033200f40158b11004630c400e8b4307920da462d8b4f00ba14b401c80f910122a3a01cc00b155e05c401e816f0046066400e83690139008e0118b4f00720194575403980462d3c029805f151e04dc0158b1100462d3c024803905122dcc000802b1622008c5a7852d054e1d8c5b385df0a7e13fc5b8406580ce014a011c02b162201ac566802316862c941e98b66804701bc0358065151e01245668aeb00562c440058aaf007a2d9c2918c51166a2c9410f86830d621acc36982a7048201e40fd8023053a09b456e402b805601a4038809d81d22b32015c00b155e00f40cc816f02e200741b48b4f0056014e1ec8acc8057002c5578171007a0fac238848102de30c41e48199003a0da462d80f90729002e056800b159a014c5b3802b151e008402780790cde304404e800b159a0fac0b781710db62d0c618806b073102760158a8f0042002c539816516022d9c281809d1622013c5cc807917ce071204ec00b159a02b4034800480a72c4403480288057002c56680ad00be0012005c3eb090211c405683cf02de05c404e800b151e0f645a7836900ca0e345a1802b075a2d9c36d87050cf602e40fd8053003a02543d9400b815a002c014807101d30f645a7400b813a012c58880e915d600845ce866d0016087c59240e9962203a403a80e3015a0fac23b847101ce2d7c08084d30996228a074c04b07b22d3c29a83750a5622145ce400b832e19f45f081c3038203a427081390015055603583e681fb06344c240f780d203da045c9cb1232)) (q (ReplayFast.packedGroup 6 0x9961238264855b12d4156419b855628f20ccc199033607920d6c1ad0b6d0e462e985ec871b12846234383849e0a8a1bbc4a506ed0df6173801485b7079416d81ea86f316b42f443778ad20dd62d5811c86db16b42f7425f8b5a047212cc25f04b21cfc1034257860e095a12dc25b040d0dae320826080ab093c02a42578d121a3c37486bd04ad0b6e01b8d1e84af0b6c12b820686b30ccc2dd8c6100a502c62e9814d085e02c42294045808a1d2a1abc5b109f50d5610c8217007a1dd21a7c31f189d0c4e01e803b04e501a618f82c306ad005611b823300d23162006c015001a036a17ac31d05e106e60dc803704e50bc6093829519f90b861db861319cd0b560fa80c30ddd0a26201837b183d06e6139828903710b0663a820c857f072c11a42ad8b761872099c2490b6616a409942a78bfe328a14fc237046214cc654427d863e16bc13e429d8b5e18dc03642978a9e118214ac289175a09ca149c34308690a26139851704ed09ee2e0872f076a119420d4275822e341a138c69d05c1068e13a8513034509be0f7820684db0cfc321831284d715bc0e242438af6188a120c72f083d08fe29b85e6845312e439342258292338a110c1790a3200fc10a41a5880e17142d481a4843f057c13885ea843b0c6c09880d102f9086e3bd878900a5018e0318ca883f707b40f2806318c506de12481b708ba17f40fd4213860a181a101c31f0b5e00bc2ae81a284030c7c3238cf483fb0c0c180891e83f7092422e83410bfe04ca0fbc5b5025e09e20f1c6470aca00ba0d8c5b3036209e20f0c1750a6e08ca0efc2ef0435076625c8c7083af16a404f41d182960e1c229419f833e06720e6c1f1068a15fc01281750a6e2fe20e0c1ef038106de18d81b70b6609d20e2c63d0cb5070e2018c768383091437441bb82de092c5f641b38c56339a0d5c1a104e5069e200803081430df4050419785e60b9c17b8196834b093414041a384ea09dc02081b88287172c0a1419d849600720bac23302ea08da0b8cbcf02e2060a0cbcbf503ee0bea0cac32b064e26020b5c32902d505d60348ca882e300ec06d416b864e282a0b2c03f02f102861cd80a10725055e1bd842c82ab071c04c81ea81ab0c8406a821882a315fc2c6413b8d7a345a09cc12f085904d62b78228826713ec08981d10541044e2e385d109f5043e07c858c82070c745e740f98af215f427d40e9809a335a06fc30703f901762da805c806b12ac01a40d98632340a06bc083039902e62018d12816f0fb4674409f863a326a04ec16b021d016625e805880a70ccc029402f863e00ba016c4c7005901fe2488cda80f70c6467f4079861e33ca03bc321185901d618b8180803f144c00f400f84d6003a005c515001501c6022874880db12a46954067808a0a72032c3450b06072c5fc405f830634dc06d405d849204cc10240598672186202ac1c7053d014e25a8c3480a3171c2e88556809f0c84656404d819633f2025c0cd1a31011e2e682a280870c740c040398196348a01ac457089100c61ce848f08cd00be2d7813e8057172c2f4402980d2318a013c4a7030500961a2857f0c4500862e48caa803f00f410981bc8033143c026401385aa0b4c24c400f82261662005c043084900160c58a468003002c000801f1512003c53b80310002002c00f8a8d1502003c53b8019000a05b40b883690042012c53f821f07a61b9454286b1078e1b4c0094021803200fc1cd401f803e0004005800f14ee2a2c00c8a8d008e2a4428e83e1150e0da4025838b00762a141568a78803f0004005800f14ee001453f8055003e2a1c1f085891521007e53f8a81071616245428a910e062a32007c0010016003c0358a871516019c53d806914fe14b40248ccb05121c543078a9504f61d8c3318a830bbe2a4c65f8a8c801f0004005801918b200040058a8b003211dc23880fb1512134c265839b02de05b40b88367007e30c400e819b102e1f7c3ff81e303160b2c42b400b812a00140058085001d004e06f81fb048100060108ba5164600945a0802700022c3c0158b4d002614b40278079003e06cc3364013974a0004587804f00422c8c0128b41004e01d4002802900f22bfc33785130026084c0de8c1103d609b41378adb08322daa015cba500022c3c0278021164600945a08027000a05b40b8802b001a01ac0148acb00f22bfc337866d042630445f080df193a0e8c378402b86d22e94010816f02e200ac57f8199007a0072015c02100022e945878b23009e00945a0802700f219bc608850d005200ec0158ada80032e940108b23004a2d040178369009600ec01e8adb15fe14340008b5d0cde30445d7402f804a01d4002816d02e22d340178aff042600f406f83c3072900be0288025168200a401d8adb0a1a014401380790cde3044015c71f16b900a60128b410a1a009c0b6817100f200ac33781fb18222e4c06f4025800a05bc0b6817106ce00fc1e380df18b607ec1098aff004a00a4587819b009600745a6804900d201b403c8acb15d219bc3368c2b187e30ec1f086770a162da45b6809f00a500a60128075009e01e4337866d18562f8461d84dd0cfe070c565821d01f605541cc401f809e003400f865c804300a40248039006a01a4033805d00be00bc54f8b0915c6008429080790cda30fc2a58b0c805f00a401a806900ba) (q (ReplayFast.packedGroup 6 0x18665880608537164c2a48594806f07ac01b81e485330a6c14c82fa880716b432385e4877f12541ce846685c31544170416f82da130c20183bf0171026e192809a800305bc05e80008cbf045c0bd46518c7a071415e85cd0aee15ec1ab85e884a718dc12985ad0cbd04ce159813289ff013427f462988ae19420bbc63902ed10be15e842e8a030d1431440478566011a1fcc4bd07f1065e177819684130c1c1044257861a095a099c34102650e4625a8500836f0acc0db42f9857a0e420cbc2f9032d1a1631b838c8d070c9433fc63919e919f619f8641047103560f880d489bf0cac26f467b848e096233cc2ab048e0f22058c2bd016119de31680528427122c1094675895e186a296c4a90a5919ce2ba80e717ad116e22d8c3283330b440cc439f85a20e7a338c169097619c2217c14d085d19c61ce8b8088eb02640f442538b92170c307825e82ef1554338825308d211d460982e702ed19c617182ef182611b40bb46298afe18a20eec3ed1139018e0ee8062840b0924102466f8be2124421b466d8b92160c281463f847a31021b3c63f06cd0e961d284588ccb166403f46638bae175427d44c185920572238c4c304fd0e7e049816286cf1274260408f811e021400e4261828211a4238826117ea008201dc0a300760d9a191c323073e0ba4609855b09f519862a4853109f5197e1c6825f05ca0b8c61b86230af6183a32ec5cd0cc1194620084ab088d190e0a28149019103ee07d8c6486cf0d9c5ec419f86ce067a0cec36703390d5e1b38356875f0d9c1d7413386ce04ca0cbc367032d06de1b381b680430d9c010405186ce014200cc3670031013e1b3804e8ab30d9c2ac40f986ce03e2087c367021d044e1b38112825b0d9c096461186ce34e2307c3671a6502f61b380bc82230d9c08840e986ce03a22ffc36718ad0d761b3835c89f70d9c27d401d86ce00722fec4c30b9609fa2f1c4010877124421d45998b321dea1a6c5a7069a174648f85b18316257a064c367017e03222d4c367018a1a7a002c0fd132a001449c45a78b4e06340c7891a8b4f23fc0c889588a4b049c66a436786ce14922cec7310e35149664b8c6b0a4915362d08d248a4b153429245998f1207622cbc54f1a410abe19d82ae8b17193c644458787f6164a2c2c62d19cd15e6325802e855f0abc57b456d862e08422b4c0930729109e2138d008a9b15343d8429f85da0a7a2abc60d0ea5154e05680b6842718cc109454d831e1e6a297c3450a5d152e39184d08a8f0fec04a81068a87158c6784541862e32d209cc5b5027114fe2b28d208a7b158c690405f89520c946788cf500bd04fe1918565027d14e61918c8680bf159402f45338c9e1594652452f8afe08da296c325030914ae25386508a4f16bc13bc31f04ed011e1248343008d14961b387be8a470c2c5f8807e8a4302540b1451f895a0fb41de451d8c563222286c4af0a19146e60284d086d316dc2f74315862a32d21b3c36906ce02541cb40318c4a00c2045c4d30115144e4ed89cf139618b44e645118906228c473818b111914363188ce08a170c5c0be436b867e0daa27bc461116913d62468487111613dc27a85098ac6097a283c3190c9e33d2282c2ab06a5140e1a2862284bf191c12f443b80fe168c67243f98672062217bc2d10bdd0ae62518d1282ab0ae40aa42e986460fe210cc3310875015615c805483b30cdc0ec405d863a0172000c2f70002153c17482188a030ccc3ca44ff8642327a02dc05b0e1d13f6187860689f3339c48d41f7859207da125c1210495113625784b1114d0f1e1a382fa82cb0f1c0b2406180c2113200dc12702c5004600d801101b5026e254809a89ef122c246888e89eb1234244888889e712242438a428497102412544f18912121c476445d88ba224a277c4a917fa028c02f44eb826e113a274c48b090e2942148c33318be0a42098c31d026200fc0be41af89d206ba270c95d134615444c940c98192007226fc3351369092e125876489a7134c0c7819111f91376090814e89af122c24684871275134e269894a81fb135c07e892c89af063c0c8890689a7063448b41658a220592262c4451295124e2fd82490e51120e6968191031e2202240c48b0912265a23bc48b091229220cecbf5033a0bea013c0cd004d1196449823d11291186457818f11210a36193828c88bb339c4524449891612242438a62888b251411e8942887f12ac222443d894601da21dc4b7027a06221abc5a706ad10e6049810684bf128412f4435865a0cac4d3442d85c609821adc2b506b5109e5fb8608884b091c1d442a58292073c15244198a1e179a05cc4a30171105628981bc858f27044de82ab1395066e0cd8a2a83630b1c0d8441383de2f2a206c0d1024a05f21fec24717950fe62b583e18b5604fa085c59b0215074e0e982a486130c241f043e785a205821f0c4930e550f7e0b3816912190f0e2538125078501560a2805487bb1bf402943d9860a0aac03f83d797d631021e9c07f0802334a12cc13d06b1095e0b3825704b205ea156c33305590f3e0568bfc87930bfc13343c381a605fa1e0ca070556282a1d8c3050c110ebe2e285cf0ab10b2e1658cd8875b0cc419c8a3e875307bc18383c481ab159c06a425d898a120a104c6b9078a0974104439f86460ec21cac2d103d50e4e2ce84090215) (ReplayFast.packedGroup 6 0xd7c1b283631a420b6469286110c8e153c21d85a1056a106c399860d07660fb443a821110f90ad64358873042315ec2fe41b38366325c3ea41b38f8a31ac0c787e081b30d841b184ad07c901ee0d987c50366136c3ea838b18d61f84255816900f61f942f986fd0dce0b3c09b813d0b721f4419d821080f703640d984db0faa0cfc0b4838b18d61f84255835b026e04f43e882b500f61f8c2f886e70b720a8c172864118310d6e0d984db0faa0e2c63587e109561b542f887e30c762d9206cc1b309b61f5419f8169071631ac3f084ab06b61f4409e86d50be203643f1435b8c560d6a26dcc6b03661f840c781b30f890e2e0d98c6b0fc2121c3ed84890fae122c28487e2836731ac0d9838b0f790f3e2cb83ba87170e2c0d985c10f6a0fb4683811702521ee41e784da8b831f0422f86d30dda1c1c25587af0f6a18cc1f6835f06c613441de87510f4617041908d0507691bee1af83630da20ec2376cc6b0f7a1b4c28580ad0f82117c1af836309561ed41f683b50b8215043a8870309a11b4e3e0836b024e04a463586d3100205a425b870e8da704a4093845f09561c243dc86d30dda1eaa369c6330fe90dae093812918d61ef43dc87ab0e0a150438141b3871631ac0d9807505b2308468c836b08be219c244887a88bf31ac245849510c90dae0568c6b06be0d941b1836b10f62194400882d0be205a425b855108b21c5c1dd436b815a0d941b184ab06d605a438685f1031e116438b82ae888f05140a485a886d7111c40141b3871606cc1b5843b08be1fec6838bfd022e02b41af8365083a1ccc30680dd0fed117e6358800887731ac38a886f091e21921b5cc6b06d6121422f846308922fa4387887a86d7200c1b58c6b1002049c08b843b0c6618b43fa854110090dae3fd8c6b06d62002366cc6b06be0d9467e817d108a0c842d1882d0836310c03c436b86d6200c2238cfd0fea1fcc3198704888f02b4065843f86be0d8c3fa87ef0fee18cc369436b86be0d941b083630dfe142c23480ad0196200c3f787f70aa20eec38b860d0e6a1e0c21f85850b720dac40241b387160d7c1b2836102d212dc0d987130d9a1bec38888670e3a142c056871f088e1cdc2e080dc8e3f04f42b6884c8e3b045c2a585f30a8221fa388c7130e2a0d7c1b28bfd1a0e317408b86a9083a1c4439646fb8d9a0e2c389871503660d7c1b188710df62ff46838c5d015a1aa438887170776153c3278cf08e2312dc0b4836506c20d8c39a84590e22111a366c38b0e261b3438ac48709122182366c38b0e2606cc38a872d0e1a0d7c1b28d07022e10740c786cc8e2b1c4c0d984b702d20d941b083630e6a1164223871d0e2a063c427471d97fa1c3238ac7151a0e1c3238ac0ad022e1aa43888c5d07da136c438471186be0d843884713836612dc0b48c6b06be0d941b0836310f621bc4328bfd1a0e317424786a9022e1074396873508b2111c388cb39030e01ac56041b3896e05a4635835f06ca0d8c2f8871117d233f40268485015a116437386d50e2e1dec2dc8137027a06cc157818f105a1c0443242af86be0d8c4108701109d06ce1578c6d109206cc40f4711896e05a43878c970e111c3e635886f0d5a21121c5cc6b094e0e2c0258cf7019a2fa45fe852b0e1e200443d84b310de21140b486ac8e1f045c38788030fea18cc21dc3650ff610ec3f9470f89561c24386c18f10b91c260b4818f0e110e2e29e870707161c2e03a8799031e1eba1c5c70b0ff61c1c38588030e8a1fcc25587050d5a133c1af836116a62d2c1c58b3c8e171c1c3e0816909561d143dc86ad0f551c2642986ad107d1c1e63587bc8e0b124437646ad8be20d7c1b283630922168c356454b86be0d941b184870dbd0f8e2a583e284230a8c17282108e071f0431687c28e0315441dd4277856609da2cec48706be0d945fe850b1006045c316841d199a134226dc35f06ca0d8c2ce43f387e6136a373c36506c21b9a37ec5f3096a1b522cec48f076a167420e46fb80ea218226ac35f06c612546688ce6893b127426a46d586ca0d8436a46f18b22169407c46ed86be0d9403f85a318891bae25d84588dcf10145d346e5897a116236fc77708391b6e2f9836506c612d462580528dab101439b84468da7339c2a886d18f0618341dd46cd90a60b643ea46b3812a056a358c09502bd1abe3f2886900961f0a356cc490a75083e10780da84ef092413b45458aca18e4678449f835207ea202c36306ca10da15cc37b093e04a415c8545080a030c047839a8d570fbc1cd46a9823e16a2277c32509dd1a9e2a7862b19e11a96190818284a7091c60e423b85da08ea0ccc19904a500060cc80008ca30664328403b833200ea047c199011d190e0cc86428cc3066433046638332198a191c199064516a60cc85a881930664064435783320d5a1d7c199075d04ce0cc8132836f06640db402183320082028c19900a115660cc855881f3066407c410f8332043a089c199022504b60cc812c8c230664308460f8332183a05ec199017904460cc8110809f0664027435d83320d7227dc19909f500760cc801c8d230cdc5ed419983321a42351c3f102111a466358c970d211a7e18e80268d0b0c9434242038592080a348c80d0fce063c40b4687861e339c2a88c788c43122c310807e8a931e043c385d90cd633b2233c63111f5))))) (q (q (q (ReplayFast.packedGroup 6 0x240c08d190d5e1fdc175816f009610fa009c009099a122c0098075030204a417e86070b42077c0ab884e83bf004c094848b099a060417e86070b4200240c781570fed004e00484cd083a063c3fb87450ff601fc3f9400989961334264848b0be20d7c1b2836307460024009854f0b3a16dc13c84590e2e0ed40568d1919fa14642ab863d079e115c03f8843103a08e419081de84f316dc26484cd0996167400483a302d220140b484d50a321fec24584cd05a6181c2d0845700fe126409382788b6f132426684cb091617c41af836506c6170405683b50e2e11640b485b71009170626484cd09961674245800906be346467e8557079e01fc31e8bb507f61eaa1e7cd1910520c541e7459d891600242f8835f06ca0d8c3bd878308b218341da80ad0b3916de1af863d168d155e43988470aae20c22ceccfd02d2122c2ce87ef0fe6155e1908cfb0aad167668c87fa84f30b2413c455786be0d942d1807f1886108224cc843085b172c31e85e4826314540bc81310b6d10761f1841d085a12c433e87f4885b130c24585f106be0d941b1867d10a6213c3fa84a717a61d140b48821107e11642e5830f0b461cb43bd84210c0e045c315842d179d10761f1886910be129c1e18c0b0dfe030c08f808f059e344400e43e38386150443c845710e501ee001807b07c6107422b862d0996325c24c818f0fee002426a836b1052152e065850b812a136e1fd810889ab30843f7449990a6213c610800910410ae61f782b8883b0f8c22b841d087f1c2c1b5441d99ee033420e818f1a32214a20ecd19055d0f8e1f188630f7633dc42a818f0ff90f8e257848b0be20d941b1841d07c61dea20ec62d09960024415832109160d7c1b1841d076a02b4352817d094621ac03f81271085107624584af0be20d941b1871707c711640b487fc80270d7c1b28363076618343c180130c110dae3dd84570f710abe3fe84570ff5070e42a845710a501ee31684af091617c41b2836300f601d40c08c211a32070c17e80ad0b42181c3bd845902d210fc066879880f7000c03d84af091617c41af836506c60abc1b5874519fa02b43cc816908b2132c38b83b50f690dae31684af091617c41b283630f5601fc3bd845902d21e6215ac127049633f42d4814b0102056a157c095192e0abc093824b19fa056c0a585a8855f18b4257848b0be20d941b1817f08b21dec03f883f031e1fca0bfc35f06ca05a43f9807f0b461e043988421022e058c16887e880f7325c1e740098aa21352001c1b300f6000c004817f0f32122c3168601095e17cc1b2836302d2063c22c87af0e9e0dac26886ff094e0fb43da417f87c614ac245862d095e17cc1b2836302fe05a40c784590ef60abc17e8321062e18244108551109d0abe316817f09160d8c1b284af0be605a422c874f09a21c5c0c7852b02fa060405680cb055e0fb4430870519be21020bfc52b091618b40bf817d015a032c15a843e82ff14ac18b831d02fe1fcc38287fa87c718b425785f3022e325c09483cf0e0a0f8c0b481270fe50f3e429818f0ff50ad667b848b06be0d8c15a80ad01961fdc3f785510da2161215accf70fee302425184af0ff60fb42ce41938aae134208dc2cf0b2d002608d807b000606cc00482b50252045c25785f306be0d941b181690a961ee4438885319ee2ff438a8861015a064a15ac4af0be60d7c1b283631a0e217437f850b1006121425380ad02d2219c0c9c4590e2e037208dc07b000606cc0c78009895e17cc1af88030f32341c16c8d09022e1fec62e8b3d0a95000e03d81b318d6000c42c87bd18d6002443d862f09b6219422f811b03261b3468c886e832731ac05680cb056a1bea08dcc6b024e04a424c400998d60d7c1b283631a0e2ff416c8d09022e02b4437886508761074399860d079d000e63581b300f617cc0048003069201d4400886f02d212f43de819319ee1a842e08681022e046c68386ad10f51706635835f06ca0d8c437843b0dbd165e32386110b9e17b221ec459105a1c5c38043e386ca0d8c248877706be0d94248841c856b1544416417f8946122c21e817f015a10fa14bc6eb0ef501ee0d9807b18d60ad414b83e30a76165c43a867d10b1165e2cb854110a9165e24585f106ca0d841b184c30cfa18f468785fd106615bc3fa84ad01ce05a45dc83e88a7721dc33e885c87c70f8c20dcc6b10f6063c40143e398d617c41f188750f7a200420d845f09fb05a42618c6b06c20d8c31e8d0f0bfa20ec2b784bb01ce101439283e889b731ac0258745093321bc382884487c7122c319818f09321ff41b083630c7a17f42b784ad07da0f8a24cc18f0ffa1e643fb841b87ae0b8c01343d78c7a08e214bc07b03660ad443f829710d21f0c635887d091617c41af836506c60f5c42f880502d212c424c853b0c1a1cc420d8c090a16128c08b841d10e5106e635887d09160d7c1b180ad01960eec2a8883087af31ac43e838b831e201219dcce7047a0f5a14bc07b03660ad443f83a30d5e21cc14b85a30e8a211a14bc87318d621f4245835f06ca106c398878106762f4c418830f052e182a19dcc6b10fa122c31584fd17a620c215ac647056a33c419d856310d10cee15a833b0a86218a19dc325071a01b4678833b0cfe31721adc64b0c6e217a19dc5a50a1e0d7c1b085fd0cc22ec215ac3a318d6) (ReplayFast.packedGroup 6 0x117a068c0c101a110165248a4300fe28921d9c487091226421b5c5df00d906b62d189908047131c011817f992e1442011c1ad004618ac61c817f080a346c4754333931e18b44c642cf873a103c1d94215803a07442f0841c80470c840d682cf00460c840d6836b031e23ac0c088e30a7e106c4748451119d008e44d8321035a0dac4538181113e11341b281f10a7e106c4528897060a168c03f877b0f021e242ec850d0b720ccc0e88899029a0d0415e8023042a0a8a1b5c1f109860d142bf85010baa175c1b544638afe050a228c4af06ca06b40f885a300fe0c2c3bd87810f12176419988db0ba605341a082bd00460a8c0e88215848a0852199c36506420ccc12386190b72074410a8bcf02fa11ac23480c108a2117e0a3801c842b0c8408b811f04d200740d080c104290abe19a80e7055d10fe0a3811f02b9106e10e841a887b17fc17d41ad992e06b220ec01d011e34420d6c365035a05fc20d841c82ff063c3198631114a05fc453441d835a18ac20288eb00ae226c46783210302238c46284cd099e17f40bf823911d20bbc2d180f301ce10720d6c365083606b2210c4ad084110ee47088e908430fb4310417f86ca05fa0d6c32103022f4c29f84210986172c31e829304fe15bc21d818f035a224221dc8c511c223a447188cf113601fc25880e707da0e7465e4421884223ac0c788a6884310840c7889f112a225c33288a48843231447488e30cca233a20ecb89171616240d683548837049c1258cfd018200740a584c082ff341c5fe811f018200740a585cb02fe114a206c337055d101630b853f07690f8e2d18117048e0aac5fd43cf818202ac23686a4876b0ed43198466876b23ac31688e887630c842924193832602da1d1c57d0b250e2e68f801f01350e26326805e850f0a1c26c437587fe2e020bbc63902ed09f63238565027e0ba42d2810e82ef15fc0bb8d0f08d200942e485c304fa183c1ba437b85d200821adc1170cf109f6010850284b71ae417f832903de096c1d440d181a200720a8c56b0ab613ea032c0650afe0d1431e81510c46170c2ac41fb85a21ad42f7835b0bd907260e48083072906b616885ed04fa17bc35a81ad03f5002e005839a86d7156400a8bf286cb0c84206436392ea168c4cd435f862e0b3e1678c5480070d7c00143618ace1652001c00309c50d7e001838884131df42f883b10c0a118c104435b85b614dc0e385da856f31ac15b42eb8aa2339c169c613016d0ade47a8c9711ca063c45042af8aea0fb46394297895214ca140c3170c8909f624f85ec84f303e411b41b38c6e06ca009c1a919d5000e00180130322063464b87f484c31734149847303be11bc32d857b0aee183c1ba84fa83bf09441d541c3834a00bc2d782c90c1e173c2f441b38bf209f4017831f0b5e11ac234855d0aaa098401082ed050209fc2bd860e82df0b242da85ee82cb100c2ae855502af173c2e284fa81b3153c12f40c7856e319a03dc57702ed004e635880118d6325c42c818b000731ac00187e106ca0d8c009886f100205a40ab887b0be2124403d8875096e11643bd80c710fa059431586db00fe212c42282bd04920c740938cfd179a05740b18295028a030404740c786c60d946358003100205a4009886f02ae21ec03d8875096e19bc34b863d0cba212c10c80e30f7a025406c80c680f701ec3158c6b0006004c437815710f612442f8880102d20d941b1816f108a0a5c03f416f98d6000c3f082b50f7901ee6358003002621bc0ab887b092217c4400807b02cb31ac001801310de055c43d8491100205a41b28363097a0594337877b0f1a322442c83050c5e01fc3038059108a16842dc82c90bd1055e0018c6b0fc214f46358003100205a4009886f0fc20d7c1b2836106c6219421d8c5d02de21d425b81b310fa0a7431b8541108a01b4678815710b216942d584591672198432d884b027a0aac5738b2f02a6341a0d9cc6b0006004c4378801087621943f081650c8e055a0b7c647002610ec0018c6b10ca200443787e102ae059443e82110c2105960b4836506c617cc372415799e2153c03685a106be0d941b187170e5a0eec21080ad022e14b20a4c54d0cf1004e635800300262002046c08d00aa020c00e411b8292034a009c00318d6004c43d84bb18d6000c3f081691a321ef406cc0ad0be231ac00187e106be0d941b180cd0196219422f843c80f713f443e401398d6000c16c87e08007000c0d9400986f61aaa001c07b095e17cc009800906ca0d8c00188710f82121c04a880302d2101422c87250e2e03644338cf70e1903661af80dd07da036405680e3018f0fec08040038026000c0b28d0717fa046c1b581c30d52192c1678081018e055a08dc16502de046c3d7416f97fa341c35480810296058416882cf101d0596009800302ca05bc0c782ae82cb004c001864702ad01ee0098009000601ec0b2887308ae21e40b7815707160d6a0b7c3850c2105960018009002601ec0b2816f02ff18dc2fe85310c2105be157818f07c5059631b815799e20d7c1b08bfd02ca13345d940d38186034c00e407b90fe21c422b841b0a75004e00482d9100601d4386400980f6122c2f8800306ca0d8c26484cd0012004c3bd845902d2055c3fb87450ff605a40bf80950f31055e245836306ca17c400184c900f6004c3bd845902d2)) (q (ReplayFast.packedGroup 6 0x116c315801f1382091c1868bb70a9e097c4e9401f85a2007a06cc0b502ce07bc11e82ff065228fc12382ab033a0c345db80d914d506764ec82d1163104d609a890d013b0bfc12a84a9064a2f3c5fe8d25022e02b401e85a1083233ac04e86791381052604e8678826b04d412a85f9068e05240b684a9064a2f3c5fe8d211a4a047c0fc8baa829317cc0f7823d05fe24ac12382ab03ce102a09ac2ff127e28fc2548325179e2ff41558117015a052404ec1ef047a1b7436c86bd0df2082c353845a8033000c00c809d026905ae323819c826b062c323819d12ed02762d88255092e0ca411e81ef016a062c04e85f304ae035c36286f908b618ac15e8951003f024c6758b7f072a007c0df81350b19035e11e830302ce1a2c12d817a813b08f40f780b50606191c0e28a6b18661a3c35e8207034233ac4ec40198032039448640198006006404e891f1a1627a204ec09d127e249c0b5819c813b12a46858325179e2ff451684470d5205ac04e401984aa006448f84a9064a2f3c5fe803d0d52035c4d8409d99e215542ae8611057a027200cc0e50031071615e825f09aa0de200cc255127e05ac48c83fb003105ae315827e81cb12a41928bcf17fa1aa40408372813b044c0e9400384c207144f1830100060126491818b12d5000e505883902d601ec31c84a905b2342c1928cf1179e01b45fe896b14360f04503854f0aba045c2d080ad0d52123c123839d04ce012436b86dd0c1a0eec00184251439000e2cf8695073a123c0b4813d04321004142828f01ca02742fa85f70b7a000a0e2c261038a27b42e8807b0c7212a4685832519e22f3c0368bfd12be27a42ae81170b42119c35441c583c609840b581c5044e0b5c0c581b312ed0b5e0d98926844f07bc11e8301044e02d40c58199133a30cc34786bd040e06846758950844f243449582ab048e07bc11e83010c2e180431a8797073a12ec073877103ce089c20586c70d9617d4371869d0c2a0a3410c85bf0ae614a41f441e7837e15a448c41c5847a05ac03d86390bf205b425482d91a160c9469b8cf1179e01b45fe8d1f0a9e157408b85a1001e02b40fc86a908320bec68b86b70d761a5436185d903ce25dc51180e7043231bc0e28a2883cf020403d83c90cf20b7c16e8a39091e0e744e0828503ce074451d41e383c625ac0d981e312ee18e413081e305ae07f40b5895f047a07bc4868497016a13e437c845b165a095a27cc167047a1a2c0bd8b2d04b50b5e2548d0b064a33c45e7806d17fa257c4c089770a9e045c2d080ad05560b5a0f1c1e309f2062c49144f98c72342c69b806d1a3e11ce67589b883c709840f184730366062c493447384c205ac0f181fd02d218e40c5834d125608f40f782ab048e310437b8b2d0dd1078e03d863917fa341c6858cf100da02b401e81170d52153c2ae85a1083211cc0f189e888e70b5c4f684678cf2039c36b8695043227fc212c66303a10b5e11e82d6883333ac163429383e213fc1908365019605f4149811f03d50f7619683dc86e70af4223816086bb05340b041e78c3e0d7429b81e6863f3464094844702b9077e31b81de84cb0aac13242f581020072174c24905e9006e04a801a85771a5c10c4293812603fa095c121025600720efc2930b9a196c15e847308d2160c2c081df09f616ac20c811c856727cc05a8932853707bc11e8d308277154409d8ce684ff07bc11e84bd04fd086e10d8ce6827704ec3c142858966345213fc5750849078e68b809108b505d614283f8804b15fc01285c902e9037e06f86f2839b039c10c403182ce30cc2008030838b15bc23341bb8c4e0ec20d1c02f0b5e0c7c0f182c300d20b340d140198576164c2ca829b0aba044c2f385a500320b6a0cec5af005e0acc2ae85550226179a09fc1a30af103be03d86390a7204fc23482e906e6169413f857b09f5019631e857f00ca07140e640bd89f224d2000c5fb068a06ec0f8831b0a5e32cc0758001017a03bc0ce44fd8c7a0a4a13bc5af04ed138e1f6847c89ab15742aa811289930c0417f88b8880f0fec69143ab880e0eaa261c42d0c66250215fc57d057d0e8e1fd83a283d703ac076801c812f0aec0e3809703d511c61b78cc886670ccc3188633135110b649a862d126d0b4e2a882d2884b039c3484337866e17cc21243cf803e163a0d1c2ed03450efe2ff83ce8263317409843b18be20efa1c5c3ed08e10dee31c842c807b00f41c543738c6e0dea162c2c507610dc61688bcc8387191c0e1416f8c7a05ba108c63d0421077e2e381de84c318e413043578c7a17f4108857706ad000e1b983710005127e51a8ce713d5015e31e805682cb059412f449987f6165222dc3010c7d0cee182833a861b0c340b3824708b511f628d81d888f70fb447041bd834a16cc27d4041837a010401e852c872f019c1cb443d9196039c453410b821610f2238c4ad191d037663480dc80e70e1c039446f8bda11bc2f7439388fa0e4a1b4c6b506d111be28b8156872711ec1c982fa879f007406880aa83e707cc1e7442d842201ec27d435786ae10b2236c3270652230a233c66308e10f96256839d07da0f9222fc48d090e24ba0c2c32101a217fc0928184864707a428c8396813712a42e7809b0645114647188e900fe233a0a8c46b0ed901160228396813717142ee815101351136060840f8296) (q (ReplayFast.packedGroup 6 0xac04e818f1325027615b8989148a05a419a82c9031a24c418e8d0b024e013467e8a5713e202b42f881ef061e154403e80790b42349c04f81a1048a1d0203ec77b0f061ba435e824503560832015c029044e070c127807d005618c419983b5056a062c261402b80fa00ac0c781c3013a0784011801309a507860e1809d098e120c0c885a7121e07bc11e8687034233ac045409d856a008c67e88a5112602b409d407d849e070c03e8333076a0ad40c6842c80fb093c015807d013a06341578936813b093c15a82af11d501f61278d2f038626344c7889b056a0784482898702ce12241f6839d03b211f43c6877d0cde104403e4049862207bc04e81a119d6252a015c02b031e01220f0c2c90b6a04bc04a83fb0d6217ac22583988093131c00282b5113900ae47082b501f900a6014802b031e01220afc095073217b429a815e809306341198930805700a4024862b03c206340c78233005610b2024c029044e08040c6818f045a08cc49a821f1252093c0fb89370b4e0c3c0b481d90f1a1e443c986c90d3a0122014c0290c56078411f89890c66268a11fc62b03c200ac19940298052090c4c442238322242a014c227040208b411982c9043e093c0fb85a703de08fc1fa84c7095a00a40c8823d122215d434880e30872022a014c98d131e0c3c0ec878d0efa181c2d08029011507de0678222805315a40fb80290bd5093e31e802a84870644119890a847f122c246890e84671a7c116c7450905089e1058961031e325c5024223812a1a8a105cc970592082c1118227031e063450b8921118a01343a282b5006227745068a1103ce2822113c2270445082e10585f1091608b40c7818d124223140218cfd009a1d1415a8a0f015a27745068a1108ae10042a8851f099e19c2116c20b044f258c0c88633112a2404021804d0e8a0ad44b3895712ca07ec4b4420b8416063c0c68a15053a2482034c2cb00d100c6124831d024e33f4223803080570b24108802b0bfa15dc0de421f8592174c0a680b10126087c67542238416063c0c68a151a162482105c96312da0644105420f86260294107420b9a16240201bc1e5006e1052104c0950732058429a85ec840f1d3c3a887890efa014c24f8a2e84070fec04a839883fb0c0411e826e83ef0fd421c413988ae138a038c2c9027207dc5f1809300e100d62dd80530e7200d20fdc4570a3d079e2c28bf70ced0786252834e83a70fd41b041c5897a04f42dd82908373091c19783a9079906d61fa80cd0209067619a8c8282eb18f40b2c57f0b2505661fa80cd1a4504761fd839a823306d42f5410f82c606d42f740d987f60e6204ec551016a0b04673407b828a0e0a00fc2090df1000e00f800280930ce42f981ef0aea039c1e28175045900f60568d2280070364001403182b2024c0dc4003992e00c4001853d0699000e64b803113e6000c4fd4031992e00c40e98a26806300c4201825f0a9e14240cc81e70c8e0e3417382e3038a059416c8c9707be01ec4c58a4714aa28cc123803d142607ec163819d0ade078201ec247067217cc18381ef066e0e44087869704460862018c6470062158c1fa859480630c1c3238c97006200f45278a471466091c10189331866046434685d9139633ac0d082690b420bda01ec031192e000c0028c97003202740244031807a17cc64b811d149e262c52384bd01ca325c499864705f200c452a411d81ca01ee64b8003000900f664b81fd0a7a00f4010c4a50c8e158c08e85a519ea0b8c1bb807b0042090c27d403d94ba00f44d341fd8c8e325c0f3817704c207f4527898b148e284c51983350976039c101893318661a2434a82190312295409b85cb047208440a882ed05c6055c6094203992e00bc67589ca83fb325c0018a19000a325c04e41e7992e29740018a668247093c0918cae82af15542ae860f02ae0eaa0f1c647094a158c1fa83770de204720e5c23d137104fe4de8247138101a6161831900d216bc09f41a780de13720cec339027a16ec63082ac82f7024c5f24135857a0d72087c9f312660acc0b38bb68083024c0ad402f864a12a467c8040803f159432384988007000c323810f005e007c4f4402f826a125c0b3801903fa191c05a819d03c617cc0f3809305a20e541b681cb12ee16bc01781c30bce183c2cd85270972045c0bd8625133a069c4d041e78c8e25dc16485af005e080c2ae82ed05e6093430780f9047e08ca0f1c177134d06760c5813580320672087c0030032022c0bb864719d60b4409a846f0d6a139c2aa810e826b09540fd403d831624fa00cc4a9064a2f3c5fe86a9010203b41fd81068007000c00c803d0c8e04d400f8a06826b282c4f1804912460c0412382ab026a059450d8c3302321a342ec8263034211ca09ac9e30092248c3238a210be6287425a80311436100c6488586809334dc6858d21082a11ca01ec0e50091006600c803d01b227a201ec019007a0c0c24b8167000604d42f98329047a07bc05a864703a60b24017854f04162edc35f82450cd2197c29341d3807a062c4bb403d807a067606c8926807b2ff4685803d19d626f209aca2d01b3191c00fc2c90b5e17ba00cc0190006007c2e885f902da12a41928bcf17fa348469281f901af003c1e3401f85fe095400c8329000608f40f7813502ce125c05a80d90be6035c12b86c50df2) (ReplayFast.packedGroup 6 0x24684804b009213a429581170016016c0ac80ab137602cc26580b506de271c05ec5a300fe310c21140b5819a0f0c295811f07ea129c1e583a1003a020408440b38be205a40248009095a009c17e82e305ca012c4e3862100fe115c3bd89b509be27240f780e10dd2091c4df40ab801205640248d091399016e004802705ce14ac08f83c3019a07ac02d4089801201240ac894a80b71bbc00e808101fd0126004802705ce0bf4295811f022e0f0c68480cd0096063c02483f502b200f407181eb1286016c044818f129d02260c784450156168c03f85490ef60d2c15589450d8602244a440ab831e002c4a3408984d631ba02dc18f12a501260c7802705ce14ac08f83c3019a0fd40ac803d01c607ac4a184ad12aa0a6c4a2403d8dde0bd408040098906002402d80890362038c00584c7069a02ac0c680fd016a00f4059898f03ce01244b140b38362038c044805b091a002c055818d001203f4263834d016a00f41f6839d095a059c2f9840d0192258c08280eb01da04b425085ad04be10ac2a78374807b05ac3448c1507ca0e041014009895a00f40048482807b120c1fa805b031a002c0558089028600f4082807f0f0a19a40b580ad1a46134a01ec05b031a120c1fa8089016600f4010898e807b131c1a6805b031a02244b181ef001602ac24181b101c607642ba878d0d221a2c262803d02d502ce0f18482815f0ce419a8a1680b7120c02d8089017e24b448284b102d2246c0d880e30c7a02bc49a80bd0ef630542f88489073a147c1f2838b08b215bc21985fd01b502be02d81b104c2134c2b4874301ed016e04489370112241419c85f3017e24b424484b102d21f4c48d81b101c60fb41ce82290ade15c407b8935017a147c064877b016602bc34a8c1508b20fe41f2810d00b503de3238586817f022409583f50362245c69180bf01ee15a2095c08907ea002c0d881c3122d048e04983e6811306440444121828a048a044c483031e23fc09589070242079c48081ef047a0ca40d880e3095a0fb41ce822b0ade02240b241e78afe18f42c341658016069426941218256241c0d883ed02420cb4071839d045215bc00584d307f60692095c483031e059409581e7024105960c7800b0156131c1a680210c7a04140b28901065208f41fa818f0012082448482a90a45059631e83f502c906960d28d2283cf063c263834d0362038c14d890107ea06c400584d3038715a4691822f034906c62a3848280930664024898c834f12b466e41a5879e33aa0b5c9050612050a055c0ab12de063449240db81b606340c78930825f0af4152834100f60072055c18f0322240a004c0950011021e0df856880e308f415583dc80d3115c2f1403388ae1882005c00b090a2fa427a800b090a2fa4243848d006601c4005848517d2135c034845e8067063c0388908801700cc00d800b192e00cc12a80870052131c1a68095034a0ac41fd812f028605ac1cc80ab02c204141c080fd026e339c6068628825f04bc29041a580660fec04a8255010e00a421882c90732058c0d38160810f00cc164809507f634a404341218242263a0a1c9090322261a095c4af1a5e04860c88910810f02541fd8163010e041a082c98d0322243a06dc2231311021e075812a80231d1467e800d0022049c16481050286021a019c07d0e8a0954019802919fa02760068011024e0b2404e837105d102762188086806701f4082874519fa00340088127059200cc043c14f02b900ce03e8cfd0e8a0b24093810502c600cc06d81f519022fa4234846b063a0694260806305e20184176823080fb325c241400b859202742f8812119fa02b45f48469024e021c119831d0016063c0b481c30362082c1b8833500fa271200dc2c90035070e0908127010e063c1b889ac813b04840938087013a063c1b889cc8243021c00582c90c7a134c241810f99d6024c087408784da002e0058043192e08cc04e818f010e048401882b5038627bc5218a511462079c52641c38016027464b808702420ad40188cfd015a08cc0c784b1038607ec100820708ae07f426883ed145d08060648a4483f727ac0fe89f0838728d40fe8a56824333f40568233031e23a447088bb01930b4c2c24087808608cc0c78a5f13ee23ac5258a53056a07ec52c400b992e02740c7818d04aa120c49b82c900e224bc043802903fa24a400580ab890602540b08643080e134a043c18f031a325c2418071125e0b2449b809d00160fd40158121049624c40fe8929028a0572015c0ab005603b406480870039002e241818f031a03f405e877b0f1201642dc809507f617ac0058162813b06cc685809d031e0634241893700e224bc0e181fd02d624a20fec13d0069070e0c7818d038624c2048c09103f907de4c189a900a6268a0d8c63d1a1d018e0d882bf032e03e413c823505da018c1394105824e0c740b68249068204141024031856200c20f0c9ef08ae27c20dec57f0c7a16420a1c2c90b96050c2c18581037a17aa0afc3fb02bd06ee5228457148506ae67e8745002200340a740ab83ea03ac1d080bf0155068e1968674826717842ca4105854e04ca04fc1bb0339027632781a280fb07bc673830f0aa201f2015c107020a0204064402999be089c014802b056e027404f818f0322242c685804d19fa268c4ae80ad0c6604ea04fc2270052)))) (q (q (ReplayFast.packedGroup 6 0x3741f240a7870213aa051c49104a5024624481a6809b0cac0574031809a00c2040c5c5075501be1138a06805309540144049872e07b201dcd23007610e2013c08f17ba0072012c1c10545006645288fb03fa237a003cc97000d002604a83fb0a8e042405180c5081e056c35483870731001e00480071176002c04a811d00ce33ac4d6400980de012400c8007004e002447480250102238c09480b906fe0dbc056847b05c102060138007003201bc02488e90aa2339c3c1860d0ef617c4244800b113605a425888cf08f60b3c21d40258032001c024806f11d2339c3c1860d0aa200240058081004a238a040c081056e339c3c087310ef617c4244845708020ef444d88cf02d2168c1d24087812a0472037c019091201bc67385510f06183404a811d06de147c2658cc8810312ac258898880df001c024800b012a04740338ceb13990126024800900d3341c30885970b9e0e140a98452809300245fe84a9064a009c0248171014a00342778d07023e0b64005802f0bf2001c0b682b71136238c22b8647171a061c4578b9705a202640f48299029d01260048d0717fa1aa4040802705b2317408e4041816e1a6c0ce4019800e009c470800b000e009c4c28009003201040248a2f012a04d2024c03f02d20cc45128247149217c418384050ef61ba40f78a0d138a048c088839f02961aa2020c007004e00645248009001628945228041145e02cc15e8a4300d2045c2904041800e009c00c8009001626140208129073e2712020ca45027a28941988a490be211dc2588169148610140dd84010ef61e1431084550d2a0f540c440198012341c5fe80bb022e009c00382d91a6e03945178019081e048c4e24019804e001c52184f3148a06ec2008007004e2614004813d03fa292c0bb8637141a01b40ce85a104821a5a003c18f000e0124003800b012a04740338ceb1285001e0c78087000e0064020806f0016131c22e877b0b3e029c04884f6814f04dc0a68899064e091c1558659051622442dc81bf05a20b6c2f54087800e010400480871122024604c83e6810f341c0a9859680df002c44b4041831e001c020800900321224005806f012a021c0ad8161022e04a415482d1057a254c4a782531291021e003814b0012051c2d4850a80df0254043843f02c2052c2d4806e810f0b444a3406f880e251a020c0091a0e2ff43548081000e02ec69b840f02c2341c08f8d3703a208541b540198032009c004800b000e063c44e8041007f04a405c837f007e02ec20786b28083265c4b8848113222534168809306ba058c1f1897a8033063c013889d004e00240038d0717fa1aa4040814b02c20b444a64007831e0024003812906fe02b402080190d0a0bac1b88952804b04a42a9837e8033009c0058971001201040038129113a06041bf80b305c60b9c05680c512f60aac043801912ca024422d40198c7a14bc01280fb0385001e0c7802707660104004800b000e0adc4ba8019134613841b180a7099618f404a8bc7179201bc08e40a78016009c003800900820ecc4ba801913460d8c27082b7012a18f41fd8bc1177e0e6c037c1af026100664c984a9064a341c31b8bfd0282045c67880ad0b420fb41ce854f07721c6c39085d90d8219e468b897f03be25a2003c02707660104004800b095600640038897113e115c03788a503ba1882037c63717fa077467880ad0a9e064a003c0410032009c180800b014e18f405a84cb08ae25cc4cf806f0aa202541fd87830f0e047432e860d0cd60dbc033897d076e001c0ff80aa816b18f404a8b7b174a2f0a055c3270a09029e013800918ba341c5fe86a90102047200cc02707660c04004800b12e222744c8840108ae00644cb806f00d2168c3c081170bb218f4043826512f60af40af4087834233ac4a640199a0e18dc5fe811719e201b4056854f0b42107c39986bd1a2e00644b2404180820adc04380090252009c263818f114e0b640c0837f113a229422e82e505c602b43bd813b0f12225433b850d113216e415e82a1038e13da043c041056e002c0c78897113e021c4528069022e0dc444840878082009c004816d098e17e425483251a0e2ff40b8811f014e184427680f504b9010600480270016063c055812906fe02b416c80b3010e0bac4b88993133225ec12382ab06b204dc020894c810f26a44d1897903ee260c3c78247055616ec371828d010e254a059c2bd063d02ae0138009012a0fec06c811d09b603140bc84e5198e041a037cce7042606b44b8403d84ea107a013c027007a012e45d8049831e224a01ec0490012009c005804b007a02ac04c83ef05a20dc41cc8161023e01bc06940ab91d2233c2538d190dea060c22888e3022e0b9417187810b46176403482b7060e0b4407088db048e09a40d0809903d9012e29e80088093009c005818f112e002429e88a5007a012423288950096063c03f83d90ef622643c481d9114e022631e865c8093063c024804b8572227a024c049094e01fc3bd87890096016c5e7811f0392034a02dc2e306f9012e0c7856f0afe068c4534049831e346437a889f022e168c03f87810bb219e40aa8898807b1184013c0091a12012c02484e9004e0b9c171852b023e045c1e180cd0016016c4f289f513de01fc3bd878907e200f40f589dd03b227dc05a836f017a0f5c0f0405b8112) (q (ReplayFast.packedGroup 6 0x228c09e84b7063a2f4c477818111e2100402040239a160052010c56d000a003c18e812700ba081413b85a1002a008400088e711f223c4182862f092216643034021863a049c15e82490e7a05b42498cfd0e8a083a00ac00111ed003e00088d4800f01fc478400598d600044518c6b0002231c00a800f000a31ac00081290616008447c862f1842346445f80ad00e204ec46e88ef057a001a010c0010656194446e8c21117e07bc0738022802b31ac0008015001e001447888c711f218bc33240158002003c195800506ce23c446380150c5603cc073802111de2f4c45f81ef0046197446e402382d20c2c2f8824704e20862010c00101ce18ac20084b702d20e74020866f027a1c9446e8351057a173432d8b870ade110c1f44015800212442008367065612dc0b4830b0be201fc3bd869508b222d416880e7033a0e7410c813711de23745e983430b9a009445f400f98d6325c00840078242046c0ae40058002003c002834904aa231c00388c8801f31ac007400786ce19345fe8d0719e207e4003400f800223dc0008005114605a400788f90be6349469086470a7e16ac2aa88bf0102237409e85bb055606e2007c0010a8a18e445f806d0b42098405c88dc801b0fac2478670800b325c002800d11d219342a1400d8002001429e8a5a800b0014474861704aa12a41928bfd1a0e004424d8171014a001e3268cf10aaa01b428783250bf205b42d2808117de0f1a002c001000a001c2a0850707e629c2003c001000e000400283250d06297461280c3071100160008015000a15046358a70800b00143158015062e30640b685f900da33c45fe8d07001e07e417d833f059619540054005800212cc0798015062e01d4006800514e226a45348a6d087a195c0b4839d091e10045698c19086e0aec520400585020012006c31701e610c40b685f917fa341c08f864f05960a5c0368cf1183200340fc800f029e0bec19f843d1706270c09e8954802b00441b388ea80230004473400b80022762003ca5b06ce297a002c0010a8229c2000c0150692004426380050a22008400a8011000a001c01182b7069200b40c780011842227c453800b112e049c0db82c9113200d409b815c801700540088007000a008c15b8bd31842002c0c788a5113e115c0254021802a0044002800700460adc255818f069200042638511018a229c6108bd309e2227c09c889c80330b240d482c5191a067a00acc97002a004400281730905005664b8011000a00544438011000e308400288e317a6008c15b800111d6226c0b481fd11b611ec0088005000e008c15b8c2111c6100422b8bd311c20c84255848b0be200cc26888cf0e9e1d440938cfd08b21df410280ad0b4209ec1d38602802b004400a8019000a223a00cc58b002a00440028886802b002c00a8047000200440038075004623cc15b856d003100560058011000a23a2005c0110a7e001a000c011098e008402f800b0052000400a8cfd0a2100a6008805f00160c6c01084c7005200142888bd30302342c31e803d113a11242558011113e229422b84010be202441ce874f16c6116201ec05f004200f42638011005200142888127020611a427e8d0b00160c6c0c08bd30956089c0c788e111d2238c46d8401027a010202fc011000a00f401088cf031e225a019c4ab002200ca01ec03d0042004426380050a2100f60238011007a3084003403d80be00f400882b7031e001c44f80ef17a6115c452804b8842227201ec0470022012c01082b7095600440038bd3184213cc23d88e308ae100431084d111d21d4431b803c80bf0044025c023000d00560f883450afe0052023c011000900860088315000d004602380b70042004402581b3112d012e06d80b70022325c44d40118022011e64b80b7076a011c6858482808f325c01080b7119e18c446c4011816e325c0088023056e017c0d9806502de026420080470042089c258818f00fa23a4470804182d2027a008c05f0366325c01080b7031e120c025807d19fa23a44708011015a15441138029008e010204ccc97016e23cc31988e280fb325c05b822c808f325c09b813d008e033a02fcc97004202dc0c788ce807b01b439785a10079008603e80990c2214fc31580b70a8613bc28e84c700420afc27b402180fa0264010851d016e2ff4683862b00be0294678855500da16ac19285f902da18ac04080d68133147401080b7076901f605b807c81030af408985ec8043325c0508099016e18ac040817701de06641308021056e12b407984f3018a226c46d88bb11c623840b4833501ce091c18381ef08ae10041ce8ac9082d028604c80b702ee03bc13080c5031e012c44c84831a4a168405c40998c5602dc12a80c900920b4468e848305a202641b885ed02c204a40ed853506d20284191404985a23474032866d0392306c04c804881b7063c06d40a189ca0fbc05040db816e18cc45240cf816e237c31988da8193131c05b84f6818b22540c788c4817f103c08a801c817b0b440874081842208e417682e30102055c1f0837a817710e43a181a481730aac17f8bfd1a0e02b408b8148816f133c266809507f62eec5d28b78816b14ac08f802a815f10c404a83fb07320e8c66385468157038c2a34005800e152c64b8007012a04742a383fb01b20dbc0718109015a033c1c084c7000a) (ReplayFast.packedGroup 6 0x5fc05b800480230014003824f0066005402380230c5e015c0084023818a0114039804700660054008830502fe001c18e8043011e124400281270592009c3a28cfd17d2130403e8163013a02b42358469190215440118427014e15bc0304045800e05fc20d8004800f03140bf8007002100160bf8005056d00ee2f8839d19a601e201ac089014a029c0c580550166021403f877b0d2a0d2402284bd00ce024c0bd8373026e03fc071804c802700cc00a803b006a33ac00982d1012603641cf81610a6a046201ac033002a00ec1fd8034807700cc02f402d8066325c00a802d0106027c03d8099064e013c03a8049097a02f405180af03a6032c07480770142042423584690aea0e741f5803b019e187409b80c8817b0a4c057c0bd00bd01d62e585ed05a2017a016c033013201d41238c9700f600b400a8327009e04f405780a3039a1a64371828b037e15a402f40338b16000c019851080c70c142f8823d08250186031829500c208ea05bc127029a130200fc32903de007c22d4053816e014c19a8080819f039c5ef819c809b01340c440c98b72054202bc62b00ad03163298057859a015a061c06b0042019204fc04f00f6062c04f4001800204fa060c0010395000e0008002817f000416340bb800210d205cc001075902de00081948153000451d40a78002231a052c00112d5028e0008a1e81430004532409f800224f204ec00111dd026e0008a368133000451e4091800228fa047c00111e102360008a60810b000450d4083800229ba040c001131501f600088a280f7000452d4075800228aa039c001117d01c600089ec80db0004500406b80022752034c0011379019e00089b880cb00044d8405f8002275a02ec00113a5016e00089d080af000445a40558002248a029c0011425013e00089a4809700045334049800229c2023c00111f101160008a2080830004501403d81f2065c11b403b8f261a743c886670976039c2ba819d014e0fa201bc00118d6296a01ac0bb0ad100ae000891880530e7c01d8122802f01ec015400d80d61c62003c001006623dc2f8800d11aa132400282b7006e23bc01a801711f218bc003877b0f120764463803d0051005e00088bf000a005c15b4037800200cc47b85f1001a22fc46a84c9000a0adc02088f9002f118c31e80571146005c23688c70bfa23740b481ef01ce00da020c001001a22fc01988f7065a18bc25c8ce70ef61e2430d81d90ade231c01e80290302016c68c4029800223dc46a88f10b4623741558028807b00040aa88b4806f15bc1fe403582520a22019c00500d20ada014c00111aa239c26488bf114623dc00388f111ba06540b485f10f021e1c29182470bb2037a00ec00113d2280429189fc803300044a840178002239c45f823d118d003664b8005056e005c00282b7001a00640f88365064200a41d78bf3042e030400e82d1006602fc078829e80670e1c0428044803b001415b840f087e058400e808309ed00a600282b7064200a4019811f02a605440c181d101a100ce1b28321179e05f422681508053001415b800d005214fc1b280190642060421f841d018205f408b800111aa239c46e82ab006500a6032800c80330d9419085d3029a04bc0a880c10305003600282b7001a005e25f849c801b001415b800d0ba6172c1a383af01360d94190818101e607cc207803505a2075400b802900322f3c0ad8469089e0e3c0994017800a0adc00b808f00e500d60008005056e103c21f815d02c2007408b8083058e00ca006c0f3000a0adc1b281f3081e054423c8321179e074400640338002235447388f711f22374478862f014500be00089ca805b00040cd4029864205b4092811f001a11fc0854019864211ac20481850725001e00088d5000e23da006c125023e0efa002c005001a0cf400c800d19fa1d1404e4027859209340eb4019801a343467e821d0182006427b40258c5e014a006cc6b0019003e1a081cf0d9e0892006c00f000a0d7c0064021800227044ec821b13a100360008011001a0084317862b000a009447c402180020084008800511ba091c15588a304b223e431e8025809222d2010c011001a0014010862f000233bc47c40218002001401280d5004222d2012c011001a00040028cef061617c447788a311f212540b484b7004a22fc2a88ce7084e1dec3c186950f121834670839d08b20a141ff844111e20fe4251812907b611c421440258002228c25b8169092a17c41ce8c2107a623c2010c4a7057a072402a81c70abe034c0f28037011a019c16a80a907a1003600088f7004a003401080011146237409e85bb1a4a19642d086e11a0e1b641ad40258002296c006800513160094013802f005218ac2a1861109de0afc4e54029800228cc123867b038a0aa416381bf08e9009e0008a5b04fa0012012c00114b600863238d251a4216ac2aa8080801b000447b8001000a05dc47c4005800a008468688c1192e009425a800d0042343400288cf112e18bc07386730536233445c82bd0042013c14183650182005c013402580420d9c0028d0d11b1003601083671a1a001446b88d905b219245fe85f311a6225c678828709b202b4200854f001a2342010c0010042231a011c00111ce23e447788bf0c5e04ea010c001000a008400780230592049c21888dd004a06ac0ae40258002))) (q (ReplayFast.packedGroup 4 0x24010402d805a00fe01b8018805b00140138033005a00ee00f89da805b001400e8027007600d4016403b804e00dc01cc06500ce09fc0054037803e001201ac0cb01d20422013c005003e00ba011c04119ce012a009c0090009000e0118033006e004c00180048047001400980270c560be40114027802600cc0028037006a008402480390076009a01cc005003a00cc027827f00be00e4036403b812e017a01ac033009e062c01b402d83160082015c0b901760202000c0010c7a008a00ac01902d20052014c3c30a5606d45e983f5019a047c0388d2303d608f44d9401580d2016c02e805f00ca01ac259848f0b460052013c0270145008601080048047161c2a3800d04050086015801f805200761fb83fb0009000e00183490062027a008c02100d50006635800508c600041ab824f0b9618f40e980110bfa08e42f282e305de02541aa85610b1208841cd400180020046168863d1a39000603380350cfa02c4029824f002218ac2fe802d0ade000400c806502d2039c0314011849e00d4011867d0162014c05f801100d219f40588053049e02fc001805f0a46007a008c003003a00fc008401f8676007c2a7863d06ae16541fa808c806b19f40174027806a01ba011c0c100c90056200803a80230d241a640078e320e62002c011000e) (q (ReplayFast.packedGroup 3 0x740ba8c970005002600282bd0022031c01b80090166022a008c341003a014400b40098012031c005c037011500260028033006e0074018803500260052001c005004e000c019803a800700fc00280270006062c010801f000a006c05f4003807e00b400180270056002400580a9000a007400880ab00450046182800503160d4c0108029052601c400f80108047024425d8169000a1bdc33586950f12062402c818b088200841d880b50135002e002818b00420a4c02080e3000a002c00f806a8017001410c86970d3a1df43c98025004605640054041800a00740c58021052610e40da80c28013001401f80270316) (ReplayFast.packedGroup 2 0x6358c97000a000400e80350015000601b8c97000600cc01780190002144c01c400180020012001cc9700260044002801d001206f400182bd012a080c003800d001d004e00e80090b1d004600e80090b1e001400e8009037a000c01b857d0ba60d0421782bd01c21a4c2f58251010e145401e40098012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21120 : (runProg 6 (evenMask 217) (s21120,get4 s21120 0) p21120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h8 h16 h20 h39 h76 h79 h80 h88 h100 h103 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u108 := (R u124 (R u100 (R u76 Z2288 76) 100) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s21120 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4235 u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1108,Z5501,Z1108,Z1108⟩,(R u45 Z2084 45),Z3158⟩,⟨⟨(R u76 Z172 76),(R (R Z4751 u8 8) u79 79),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1369,(R Z5982 u88 88),Z1369,Z1369⟩,(R u109 Z2326 109),Z3413⟩,⟨⟨(R Z401 u80 80),(R Z5059 u79 79),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u29 Z1502 29),Z6382,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2525 49),Z3632⟩,⟨⟨(R Z720 u80 80),(R Z5253 u79 79),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1765,Z7029,Z1765,Z1765⟩,Z2828,Z3876⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4327,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1155,Z5580,Z1155,Z1155⟩,Z2161,Z3258⟩,⟨⟨(R u1 Z207 1),(R (R Z4778 u8 8) u79 79),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1408,(R Z6054 u88 88),Z1408,Z1408⟩,(R u109 Z2361 109),Z3470⟩,⟨⟨(R u76 Z488 76),Z5104,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1534 93),(R (R Z6466 u88 88) u108 108),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2578 49),Z3679⟩,⟨⟨Z883,(R Z5298 u79 79),Z883,Z883⟩,⟨(R u109 Z1906 109),Z7523,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2946,(R Z3990 u8 8)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4435,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z5707,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,Z2205,(R u124 Z3297 124)⟩,⟨⟨Z281,(R Z4813 u8 8),Z281,Z281⟩,⟨(R u76 Z1451 76),Z6131,(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R u109 Z2411 109),Z3534⟩,⟨⟨(R Z534 u12 12),Z5192,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1590 93),(R Z6546 u116 116),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R (R Z2652 u20 20) u36 36) u60 60),Z3733⟩,⟨⟨(R Z957 u20 20),(R Z5358 u20 20),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1963,Z7816,Z1963,Z1963⟩,(R Z3023 u60 60),(R Z4043 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4595,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1323,Z5797,Z1323,Z1323⟩,(R u45 Z2299 45),Z3324⟩,⟨⟨Z299,(R Z4850 u8 8),Z299,Z299⟩,⟨(R u29 Z1483 29),Z6238,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2497 49),Z3574⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),(R Z5222 u79 79),(R (R (R u76 Z616 76) u80 80) u108 108),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6638 u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u120 Z2773 120),Z3797⟩,⟨⟨Z1029,Z5424,Z1029,Z1029⟩,(R u39 Z1996 39),(R u124 Z3085 124),Z4171⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4256 u20 20),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1117,Z5521,Z1117,Z1117⟩,(R u109 Z2122 109),Z3182⟩,⟨⟨Z179,(R Z4759 u8 8),Z179,Z179⟩,⟨Z1380,Z5998,Z1380,Z1380⟩,(R u45 Z2331 45),Z3451⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z5066 u79 79),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u29 Z1506 29),Z6414,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2530 49),Z3639⟩,⟨⟨Z750,(R Z5262 u79 79),Z750,Z750⟩,⟨(R Z1817 u103 103),(R Z7145 u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u120 Z2869 120),Z3880⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4343,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1170,Z5638,Z1170,Z1170⟩,(R Z2184 u108 108),Z3263⟩,⟨⟨(R u65 Z233 65),(R (R Z4784 u8 8) u20 20),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1413,Z6070,Z1413,Z1413⟩,(R u109 Z2365 109),Z3495⟩,⟨⟨(R u76 Z498 76),Z5127,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u29 Z1555 29),(R Z6482 u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2589 49),Z3686⟩,⟨⟨Z920,(R Z5312 u79 79),Z920,Z920⟩,⟨Z1931,Z7542,Z1931,Z1931⟩,(R u124 Z2976 124),(R Z3996 u8 8)⟩⟩,⟨⟨⟨Z88,Z4479,Z88,Z88⟩,⟨(R u93 Z1281 93),Z5723,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2212,(R u124 Z3302 124)⟩,⟨⟨Z286,(R Z4824 u8 8),Z286,Z286⟩,⟨(R u124 (R u76 Z1455 76) 124),(R Z6143 u108 108),(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,(R u16 Z2442 16),Z3540⟩,⟨⟨(R u76 Z546 76),(R (R Z5196 u20 20) u79 79),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1606,Z6570,Z1606,Z1606⟩,(R u113 Z2708 113),Z3739⟩,⟨⟨Z968,(R Z5367 u20 20),Z968,Z968⟩,⟨Z1971,(R Z7831 u108 108),Z1971,Z1971⟩,(R u124 Z3030 124),(R Z4128 u20 20)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4619,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1332,Z5816,Z1332,Z1332⟩,(R u109 Z2313 109),Z3337⟩,⟨⟨(R Z321 u8 8),(R Z4857 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1487 93),(R Z6270 u116 116),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2508 113),Z3589⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5229 u79 79),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6658 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2777,Z3813⟩,⟨⟨(R Z1039 u116 116),Z5438,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u39 Z2003 39),(R u124 (R Z3101 u108 108) 124),(R (R Z4191 u20 20) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4272 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1131,Z5536,Z1131,Z1131⟩,Z2139,Z3207⟩,⟨⟨(R u100 Z183 100),(R (R (R Z4768 u8 8) u20 20) u79 79),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1386,Z6014,Z1386,Z1386⟩,(R u45 Z2335 45),Z3456⟩,⟨⟨(R u65 Z434 65),(R Z5072 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1510 29),Z6430,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2554 113),Z3647⟩,⟨⟨(R u16 Z793 16),(R Z5278 u79 79),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u100 Z1857 100),Z7207,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u120 (R Z2890 u88 88) 120),Z3884⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4367,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1195 u88 88),Z5656,(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2189,Z3274⟩,⟨⟨Z265,(R (R Z4790 u8 8) u20 20),Z265,Z265⟩,⟨(R u76 Z1442 76),Z6086,(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R u45 Z2386 45),Z3501⟩,⟨⟨Z502,Z5142,Z502,Z502⟩,⟨(R u29 Z1565 29),Z6502,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2613 113),Z3710⟩,⟨⟨Z924,(R Z5322 u20 20),Z924,Z924⟩,⟨Z1943,(R Z7734 u108 108),Z1943,Z1943⟩,(R u124 Z2986 124),(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4520,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1293 93),Z5736,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R Z2238 u108 108),(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z290,(R Z4829 u8 8),Z290,Z290⟩,⟨(R u124 (R u76 Z1459 76) 124),Z6156,(R u124 (R u76 Z1459 76) 124),(R u124 (R u76 Z1459 76) 124)⟩,Z2456,Z3546⟩,⟨⟨(R u76 Z593 76),(R (R Z5203 u20 20) u79 79),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u16 Z1625 16),Z6586,(R u16 Z1625 16),(R u16 Z1625 16)⟩,Z2754,Z3759⟩,⟨⟨Z980,(R Z5385 u20 20),Z980,Z980⟩,Z1975,(R u124 Z3034 124),Z4143⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4667,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1353,Z5868,Z1353,Z1353⟩,(R u109 Z2317 109),Z3353⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4884 u8 8),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u93 Z1491 93),(R Z6354 u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2514 113),Z3595⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5238 u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1729,Z6678,Z1729,Z1729⟩,(R u39 Z2804 39),Z3850⟩,⟨⟨(R u93 Z1070 93),Z5458,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u100 Z2069 100),(R u45 (R u29 Z3115 29) 45),(R Z4196 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4314,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1145 u88 88),Z5554,(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2156,Z3234⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R (R Z4772 u8 8) u79 79),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1400,Z6034,Z1400,Z1400⟩,(R u45 Z2339 45),Z3463⟩,⟨⟨Z478,(R Z5083 u20 20),Z478,Z478⟩,⟨(R u93 Z1530 93),(R Z6451 u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2558 113),Z3672⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5284 u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),Z7390,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,(R u113 Z2928 113),(R (R Z3983 u8 8) u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4401,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1199 u88 88),Z5688,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2197,(R u120 Z3292 120)⟩,⟨⟨(R Z270 u8 8),(R Z4800 u8 8),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u76 Z1447 76),Z6114,(R u76 Z1447 76),(R u76 Z1447 76)⟩,(R u45 (R u39 Z2396 39) 45),Z3528⟩,⟨⟨Z524,Z5160,Z524,Z524⟩,⟨(R u29 Z1569 29),Z6535,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2617 113),Z3722⟩,⟨⟨Z932,(R Z5335 u20 20),Z932,Z932⟩,⟨Z1948,Z7789,Z1948,Z1948⟩,Z2999,(R Z4023 u8 8)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4535,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1310,Z5742,Z1310,Z1310⟩,(R (R (R Z2266 u12 12) u36 36) u60 60),Z3317⟩,⟨⟨Z295,(R Z4837 u8 8),Z295,Z295⟩,⟨(R u29 Z1474 29),Z6202,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R (R Z2486 u80 80) u108 108),Z3564⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z5211 u79 79),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6614,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u120 Z2764 120),Z3773⟩,⟨⟨Z986,(R Z5411 u20 20),Z986,Z986⟩,(R u39 Z1984 39),Z3044,Z4156⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z4691,(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1357,Z5962,Z1357,Z1357⟩,(R u109 Z2322 109),Z3373⟩,⟨⟨Z380,(R Z4897 u8 8),Z380,Z380⟩,⟨(R u93 Z1497 93),Z6369,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2519 113),Z3615⟩,⟨⟨(R u16 Z684 16),(R Z5245 u79 79),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R Z1736 u36 36),(R Z6856 u108 108),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u120 Z2817 120),Z3868⟩,⟨⟨Z1091,Z5474,Z1091,Z1091⟩,(R u100 Z2074 100),(R u109 (R u93 Z3141 93) 109),(R Z4220 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4247 u79 79),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1111,Z5502,Z1111,Z1111⟩,(R u109 Z2110 109),Z3179⟩,⟨⟨(R u76 Z175 76),(R (R Z4752 u8 8) u20 20),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1370,Z5986,Z1370,Z1370⟩,(R u109 Z2328 109),Z3417⟩,⟨⟨(R Z402 u88 88),(R Z5060 u79 79),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u29 Z1503 29),Z6386,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2526 49),Z3633⟩,⟨⟨(R Z721 u80 80),(R Z5256 u79 79),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1789 u36 36),Z7067,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2831,Z3877⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4328,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1158,Z5593,Z1158,Z1158⟩,Z2162,Z3259⟩,⟨⟨(R u65 Z221 65),(R (R Z4779 u8 8) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1409,Z6058,Z1409,Z1409⟩,(R u109 Z2362 109),Z3488⟩,⟨⟨(R u76 Z489 76),Z5110,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1535 93),(R (R Z6470 u88 88) u116 116),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2579 49),Z3680⟩,⟨⟨(R Z904 u20 20),(R Z5301 u79 79),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1924,Z7531,Z1924,Z1924⟩,Z2965,(R Z3991 u8 8)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4447,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z5718,(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,Z2209,(R u120 Z3299 120)⟩,⟨⟨Z282,(R Z4814 u8 8),Z282,Z282⟩,⟨(R u124 Z1452 124),Z6134,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u109 Z2420 109),Z3536⟩,⟨⟨(R Z536 u12 12),(R (R Z5193 u20 20) u79 79),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1592 93),Z6550,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),Z3735⟩,⟨⟨(R Z959 u20 20),(R Z5362 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1966,(R (R Z7822 u108 108) u116 116),Z1966,Z1966⟩,(R u124 Z3026 124),(R Z4047 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4599,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1328,Z5800,Z1328,Z1328⟩,(R u45 Z2301 45),Z3325⟩,⟨⟨Z300,(R Z4852 u8 8),Z300,Z300⟩,⟨(R u93 Z1484 93),Z6242,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2505 49),Z3575⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),(R Z5224 u79 79),(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6649 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u120 Z2774 120),Z3799⟩,⟨⟨(R Z1036 u88 88),Z5426,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u39 Z1998 39),(R u124 Z3091 124),Z4183⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4258 u20 20),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1119,Z5527,Z1119,Z1119⟩,Z2133,Z3183⟩,⟨⟨(R u100 Z180 100),(R Z4761 u8 8),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1381,(R Z6002 u108 108),Z1381,Z1381⟩,(R u45 Z2332 45),Z3452⟩,⟨⟨(R u1 Z408 1),(R Z5067 u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1507 29),Z6418,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2531 49),Z3641⟩,⟨⟨(R u16 Z780 16),(R Z5263 u79 79),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u100 Z1845 100),(R Z7155 u108 108),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u120 Z2874 120),Z3881⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4347,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1172,Z5645,Z1172,Z1172⟩,(R Z2185 u108 108),Z3264⟩,⟨⟨Z244,(R (R Z4785 u8 8) u20 20),Z244,Z244⟩,⟨Z1414,(R Z6074 u108 108),Z1414,Z1414⟩,(R u45 Z2383 45),Z3496⟩,⟨⟨(R u76 Z499 76),Z5133,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1556 29),(R Z6486 u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2590 49),Z3688⟩,⟨⟨Z921,(R Z5313 u20 20),Z921,Z921⟩,⟨Z1936,Z7543,Z1936,Z1936⟩,(R u124 Z2983 124),(R Z3999 u8 8)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4495,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1286 93),Z5724,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2235,(R u124 Z3303 124)⟩,⟨⟨Z287,(R Z4825 u8 8),Z287,Z287⟩,⟨(R u76 Z1456 76),(R Z6146 u116 116),(R u76 Z1456 76),(R u76 Z1456 76)⟩,(R u16 Z2453 16),Z3542⟩,⟨⟨(R u76 Z547 76),(R (R Z5197 u20 20) u79 79),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u16 Z1612 16),(R Z6573 u108 108),(R u16 Z1612 16),(R u16 Z1612 16)⟩,(R u113 Z2714 113),Z3741⟩,⟨⟨Z969,(R Z5368 u20 20),Z969,Z969⟩,⟨Z1972,(R Z7835 u116 116),Z1972,Z1972⟩,(R u124 Z3031 124),Z4132⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4651,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1343,Z5846,Z1343,Z1343⟩,(R u109 Z2314 109),Z3339⟩,⟨⟨Z329,(R Z4858 u8 8),Z329,Z329⟩,⟨(R u93 Z1488 93),Z6274,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2509 113),Z3591⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5230 u79 79),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6662 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2778,Z3816⟩,⟨⟨(R (R Z1040 u88 88) u116 116),Z5443,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,Z2030,(R u124 (R (R Z3102 u108 108) u116 116) 124),(R (R Z4192 u20 20) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4278 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1140,Z5537,Z1140,Z1140⟩,Z2150,Z3208⟩,⟨⟨(R u76 Z184 76),(R (R Z4769 u8 8) u79 79),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1394,Z6018,Z1394,Z1394⟩,(R u45 Z2336 45),Z3458⟩,⟨⟨(R u65 Z440 65),(R Z5073 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1527 93),Z6434,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2555 113),Z3649⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),(R Z5279 u79 79),(R u16 (R (R Z803 u8 8) u12 12) 16),(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),Z7285,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,(R u120 (R (R Z2891 u88 88) u116 116) 120),Z3885⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4379,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1196 u88 88),Z5658,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2191,Z3280⟩,⟨⟨Z266,(R (R Z4793 u8 8) u20 20),Z266,Z266⟩,⟨(R u124 Z1443 124),Z6090,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u45 (R u39 Z2393 39) 45),Z3505⟩,⟨⟨Z504,Z5143,Z504,Z504⟩,⟨(R u29 Z1566 29),(R Z6510 u116 116),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2614 113),Z3712⟩,⟨⟨Z925,(R Z5328 u20 20),Z925,Z925⟩,⟨Z1945,Z7740,Z1945,Z1945⟩,(R u124 Z2987 124),(R Z4014 u8 8)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4527,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1304,Z5737,Z1304,Z1304⟩,(R Z2239 u108 108),(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨Z291,(R Z4831 u8 8),Z291,Z291⟩,⟨(R u29 Z1471 29),Z6167,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R (R Z2483 u80 80) u108 108),Z3547⟩,⟨⟨(R u76 Z594 76),(R (R Z5206 u20 20) u79 79),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1628,(R Z6601 u108 108),Z1628,Z1628⟩,(R Z2757 u56 56),Z3761⟩,⟨⟨Z982,(R Z5398 u20 20),Z982,Z982⟩,Z1976,(R u124 Z3035 124),Z4145⟩⟩,⟨⟨⟨Z139,Z4671,Z139,Z139⟩,⟨Z1354,Z5935,Z1354,Z1354⟩,(R u109 Z2318 109),Z3355⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4887 u8 8),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R u93 Z1493 93),Z6362,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2515 113),Z3596⟩,⟨⟨Z671,(R Z5240 u79 79),Z671,Z671⟩,⟨Z1730,Z6682,Z1730,Z1730⟩,(R u39 Z2806 39),Z3854⟩,⟨⟨(R u93 Z1076 93),Z5459,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u120 Z2070 120),(R u45 (R u29 Z3121 29) 45),(R Z4203 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4316,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1146,Z5567,Z1146,Z1146⟩,Z2157,Z3235⟩,⟨⟨Z194,(R (R Z4773 u8 8) u79 79),Z194,Z194⟩,⟨Z1403,Z6038,Z1403,Z1403⟩,(R u109 Z2358 109),Z3464⟩,⟨⟨(R Z480 u12 12),Z5091,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1531 93),(R Z6454 u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2575,Z3674⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5292 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),Z7493,(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,(R u113 Z2934 113),(R (R Z3984 u8 8) u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4403,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1200,Z5693,Z1200,Z1200⟩,Z2198,Z3294⟩,⟨⟨Z275,(R Z4802 u8 8),Z275,Z275⟩,⟨(R u124 Z1448 124),Z6118,(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R u45 (R u39 Z2397 39) 45),Z3530⟩,⟨⟨Z528,Z5176,Z528,Z528⟩,⟨(R u93 Z1580 93),Z6538,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R (R Z2649 u36 36) u56 56) u60 60),Z3725⟩,⟨⟨Z933,(R Z5341 u20 20),Z933,Z933⟩,⟨Z1949,(R (R Z7797 u108 108) u116 116),Z1949,Z1949⟩,Z3018,(R Z4027 u8 8)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4536,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1315,Z5745,Z1315,Z1315⟩,(R (R (R Z2267 u12 12) u36 36) u60 60),Z3318⟩,⟨⟨Z296,(R Z4838 u8 8),Z296,Z296⟩,⟨(R u29 Z1477 29),(R Z6210 u116 116),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R (R Z2487 u80 80) u108 108),Z3566⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R Z5213 u79 79),(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6626,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2769,Z3793⟩,⟨⟨Z988,(R Z5417 u20 20),Z988,Z988⟩,(R u39 Z1987 39),Z3051,Z4163⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4703,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1359,Z5966,Z1359,Z1359⟩,(R u109 Z2323 109),Z3375⟩,⟨⟨Z383,(R Z4903 u8 8),Z383,Z383⟩,⟨(R u93 Z1499 93),Z6371,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2521 113),Z3617⟩,⟨⟨Z696,(R Z5249 u79 79),Z696,Z696⟩,⟨(R u100 Z1749 100),(R Z6868 u108 108),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u120 Z2818 120),Z3873⟩,⟨⟨Z1095,Z5476,Z1095,Z1095⟩,(R u120 (R u100 Z2075 100) 120),(R u109 (R u93 Z3147 93) 109),(R Z4227 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4251 u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1114,Z5510,Z1114,Z1114⟩,(R u109 Z2116 109),Z3180⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R Z4753 u8 8),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1374,Z5990,Z1374,Z1374⟩,Z2329,Z3422⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z5062 u79 79),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u29 Z1504 29),(R Z6402 u88 88),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2528 49),Z3635⟩,⟨⟨Z722,(R Z5259 u79 79),Z722,Z722⟩,⟨(R u100 Z1799 100),Z7087,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R Z2839 u103 103),Z3878⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4334,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1167,Z5599,Z1167,Z1167⟩,Z2182,Z3260⟩,⟨⟨(R u65 Z226 65),(R (R Z4782 u8 8) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1410,Z6062,Z1410,Z1410⟩,(R u109 Z2363 109),Z3489⟩,⟨⟨(R u76 Z496 76),Z5116,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1536 93),(R Z6474 u88 88),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2587 49),Z3682⟩,⟨⟨(R Z906 u20 20),(R Z5305 u79 79),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1925,(R Z7539 u108 108),Z1925,Z1925⟩,(R u124 Z2973 124),(R Z3992 u8 8)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4451,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1254,Z5719,Z1254,Z1254⟩,Z2210,Z3300⟩,⟨⟨Z284,(R Z4815 u8 8),Z284,Z284⟩,⟨(R u76 Z1453 76),Z6138,(R u76 Z1453 76),(R u76 Z1453 76)⟩,(R (R Z2433 u79 79) u103 103),Z3538⟩,⟨⟨(R u76 Z541 76),(R (R Z5194 u20 20) u79 79),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1594 93),Z6554,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),Z3737⟩,⟨⟨(R Z960 u20 20),(R Z5364 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1968,(R Z7825 u108 108),Z1968,Z1968⟩,(R u124 Z3028 124),(R Z4123 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4603,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1329,Z5809,Z1329,Z1329⟩,(R u45 Z2306 45),Z3328⟩,⟨⟨(R u39 Z315 39),(R Z4853 u8 8),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u93 Z1485 93),(R Z6246 u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2506 113),Z3581⟩,⟨⟨Z618,(R Z5226 u79 79),Z618,Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6651 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u120 Z2775 120),Z3800⟩,⟨⟨(R (R Z1037 u88 88) u116 116),Z5432,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,(R u39 Z1999 39),(R u124 (R (R Z3099 u108 108) u116 116) 124),Z4187⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4270 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1120,Z5533,Z1120,Z1120⟩,Z2136,Z3205⟩,⟨⟨(R u76 Z181 76),(R Z4763 u8 8),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1382,(R Z6006 u116 116),Z1382,Z1382⟩,(R u45 Z2333 45),Z3454⟩,⟨⟨(R u1 Z421 1),(R Z5068 u79 79),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1508 29),(R Z6422 u108 108),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2532 49),Z3642⟩,⟨⟨(R u16 Z781 16),(R Z5266 u79 79),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u100 Z1848 100),(R Z7157 u108 108),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u120 (R (R Z2888 u88 88) u116 116) 120),Z3882⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4351,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1174,Z5646,Z1174,Z1174⟩,(R Z2186 u108 108),Z3267⟩,⟨⟨Z247,(R (R Z4786 u8 8) u20 20),Z247,Z247⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R Z6078 u116 116),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,(R u45 (R u39 Z2384 39) 45),Z3498⟩,⟨⟨(R u76 Z500 76),Z5139,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1557 29),(R Z6491 u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2591 49),Z3707⟩,⟨⟨Z922,(R Z5316 u20 20),Z922,Z922⟩,⟨Z1937,Z7544,Z1937,Z1937⟩,(R u124 Z2984 124),(R Z4006 u8 8)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4507,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1287 93),Z5732,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R Z2236 u108 108),(R u120 Z3304 120)⟩,⟨⟨Z288,(R Z4826 u8 8),Z288,Z288⟩,⟨(R u124 Z1457 124),Z6150,(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R u16 Z2454 16),Z3543⟩,⟨⟨(R u76 Z548 76),(R (R Z5199 u20 20) u79 79),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u16 Z1623 16),(R Z6578 u116 116),(R u16 Z1623 16),(R u16 Z1623 16)⟩,Z2731,Z3756⟩,⟨⟨Z970,(R Z5371 u20 20),Z970,Z970⟩,Z1973,(R u124 Z3032 124),Z4134⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4652,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1347,Z5852,Z1347,Z1347⟩,(R u109 Z2315 109),Z3351⟩,⟨⟨Z332,(R Z4869 u8 8),Z332,Z332⟩,⟨(R u93 Z1489 93),Z6278,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2512 113),Z3593⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5233 u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6666 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2785,Z3823⟩,⟨⟨(R (R Z1041 u88 88) u116 116),Z5449,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,(R u39 Z2032 39),(R u124 (R (R Z3103 u108 108) u116 116) 124),(R Z4194 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4280 u20 20),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1142 u88 88),Z5540,(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2151,Z3209⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z4770 u8 8) u79 79),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1395,Z6022,Z1395,Z1395⟩,(R u45 Z2337 45),Z3460⟩,⟨⟨Z455,(R Z5074 u20 20),Z455,Z455⟩,⟨(R u93 Z1528 93),Z6442,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2556 113),Z3651⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5280 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u100 Z1867 100) u116 116),Z7312,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R u120 (R (R Z2892 u88 88) u116 116) 120),Z3886⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4386,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1197 u88 88),Z5661,(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2193,(R (R Z3285 u56 56) u60 60)⟩,⟨⟨Z267,(R (R Z4794 u8 8) u20 20),Z267,Z267⟩,⟨(R u76 Z1445 76),Z6094,(R u76 Z1445 76),(R u76 Z1445 76)⟩,(R u45 Z2394 45),Z3506⟩,⟨⟨Z510,Z5146,Z510,Z510⟩,⟨(R u29 Z1567 29),Z6514,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2615 113),Z3716⟩,⟨⟨Z926,(R Z5329 u20 20),Z926,Z926⟩,⟨Z1946,Z7747,Z1946,Z1946⟩,(R u124 Z2988 124),(R Z4015 u8 8)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4531,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1307,Z5738,Z1307,Z1307⟩,(R Z2240 u108 108),(R u124 Z3309 124)⟩,⟨⟨Z293,(R Z4833 u8 8),Z293,Z293⟩,⟨(R u29 Z1472 29),(R Z6186 u88 88),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R (R Z2484 u80 80) u108 108),Z3550⟩,⟨⟨(R u76 Z599 76),(R (R Z5207 u20 20) u79 79),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6606 u116 116),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u120 Z2762 120),Z3762⟩,⟨⟨Z984,(R Z5403 u20 20),Z984,Z984⟩,(R u39 Z1981 39),Z3037,Z4147⟩⟩,⟨⟨⟨Z141,Z4675,Z141,Z141⟩,⟨Z1355,Z5954,Z1355,Z1355⟩,(R u109 Z2319 109),Z3357⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4889 u8 8),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R u93 Z1494 93),Z6366,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2516 113),Z3613⟩,⟨⟨(R u16 Z682 16),(R Z5241 u79 79),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1734 u36 36),Z6694,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u39 Z2807 39),Z3861⟩,⟨⟨(R u93 Z1082 93),Z5462,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u120 Z2072 120),(R u45 (R u29 Z3124 29) 45),(R Z4211 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4319,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1148,Z5572,Z1148,Z1148⟩,Z2158,Z3237⟩,⟨⟨(R u1 Z195 1),(R (R Z4775 u8 8) u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1406,Z6046,Z1406,Z1406⟩,(R u109 Z2359 109),Z3465⟩,⟨⟨(R Z481 u12 12),Z5093,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1532 93),(R Z6458 u88 88),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2576 49),Z3675⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5293 u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z7504 u88 88),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u113 Z2939 113),(R (R Z3986 u8 8) u20 20)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4416,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1203,Z5700,Z1203,Z1203⟩,Z2199,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨Z276,(R Z4804 u8 8),Z276,Z276⟩,⟨(R u124 (R u76 Z1449 76) 124),(R Z6122 u88 88),(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,(R u45 Z2398 45),Z3531⟩,⟨⟨Z531,Z5185,Z531,Z531⟩,⟨(R u93 Z1581 93),(R Z6541 u108 108),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),Z3726⟩,⟨⟨Z934,(R Z5347 u20 20),Z934,Z934⟩,⟨Z1950,Z7810,Z1950,Z1950⟩,Z3019,(R Z4031 u8 8)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4547,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1316,Z5746,Z1316,Z1316⟩,(R (R (R Z2268 u12 12) u36 36) u60 60),Z3319⟩,⟨⟨Z297,(R Z4844 u8 8),Z297,Z297⟩,⟨(R u29 Z1478 29),Z6214,(R u29 Z1478 29),(R u29 Z1478 29)⟩,(R u49 Z2490 49),Z3568⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R Z5216 u79 79),(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6630 u108 108) u116 116),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u120 Z2771 120),Z3794⟩,⟨⟨Z1018,Z5420,Z1018,Z1018⟩,(R u39 Z1990 39),(R u124 Z3079 124),Z4168⟩⟩,⟨⟨⟨(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),Z4707,(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36)⟩,⟨Z1360,Z5974,Z1360,Z1360⟩,(R u109 Z2324 109),Z3382⟩,⟨⟨Z386,(R (R Z5057 u20 20) u79 79),Z386,Z386⟩,⟨Z1500,(R Z6374 u108 108),Z1500,Z1500⟩,(R u49 Z2523 49),Z3619⟩,⟨⟨(R Z718 u80 80),(R Z5251 u79 79),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u100 Z1750 100),Z6876,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u120 Z2820 120),Z3874⟩,⟨⟨Z1096,Z5489,Z1096,Z1096⟩,(R u120 Z2076 120),(R u109 (R u93 Z3150 93) 109),(R Z4231 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4254 u20 20),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1116,Z5516,Z1116,Z1116⟩,(R u109 Z2121 109),Z3181⟩,⟨⟨(R u76 Z178 76),(R Z4757 u8 8),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1377,Z5994,Z1377,Z1377⟩,(R u45 Z2330 45),Z3427⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z5064 u79 79),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u29 Z1505 29),Z6410,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2529 49),Z3637⟩,⟨⟨(R u16 Z729 16),(R Z5261 u79 79),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u100 Z1800 100),Z7126,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u120 Z2868 120),Z3879⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4336,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1169,Z5603,Z1169,Z1169⟩,(R Z2183 u108 108),Z3261⟩,⟨⟨(R u65 Z227 65),(R (R Z4783 u8 8) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1411,Z6066,Z1411,Z1411⟩,(R u109 Z2364 109),Z3491⟩,⟨⟨(R u76 Z497 76),Z5122,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1554 29),(R Z6478 u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2588 49),Z3684⟩,⟨⟨(R Z907 u20 20),(R Z5306 u79 79),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1930,(R Z7540 u116 116),Z1930,Z1930⟩,(R u124 Z2975 124),(R Z3994 u8 8)⟩⟩,⟨⟨⟨Z87,Z4467,Z87,Z87⟩,⟨(R u29 Z1255 29),Z5720,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2211,(R u124 (R u120 Z3301 120) 124)⟩,⟨⟨Z285,(R Z4821 u8 8),Z285,Z285⟩,⟨(R u124 Z1454 124),(R Z6142 u108 108),(R u124 Z1454 124),(R u124 Z1454 124)⟩,Z2435,Z3539⟩,⟨⟨(R u76 Z542 76),(R (R Z5195 u20 20) u79 79),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R Z1604 u79 79),Z6565,(R Z1604 u79 79),(R Z1604 u79 79)⟩,(R u49 Z2682 49),Z3738⟩,⟨⟨Z967,(R Z5366 u20 20),Z967,Z967⟩,⟨Z1969,(R Z7826 u108 108),Z1969,Z1969⟩,(R u124 Z3029 124),(R Z4126 u20 20)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4615,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1330,Z5810,Z1330,Z1330⟩,(R u45 Z2312 45),Z3335⟩,⟨⟨(R u39 Z320 39),(R Z4854 u8 8),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1486 93),Z6255,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2507 113),Z3585⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5228 u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6654 u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u120 Z2776 120),Z3811⟩,⟨⟨(R (R Z1038 u88 88) u116 116),Z5434,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,(R u39 Z2001 39),(R u124 (R Z3100 u116 116) 124),(R (R Z4190 u20 20) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4271 u20 20),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1127,Z5535,Z1127,Z1127⟩,Z2138,Z3206⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4766 u8 8),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1383,Z6010,Z1383,Z1383⟩,(R u45 Z2334 45),Z3455⟩,⟨⟨Z429,(R Z5071 u79 79),Z429,Z429⟩,⟨(R u29 Z1509 29),(R Z6426 u116 116),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2553 113),Z3644⟩,⟨⟨(R u16 Z787 16),(R Z5267 u79 79),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u100 Z1851 100),Z7165,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u120 (R (R Z2889 u88 88) u116 116) 120),Z3883⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4352,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1193,Z5654,Z1193,Z1193⟩,(R Z2188 u108 108),Z3268⟩,⟨⟨Z257,(R (R Z4788 u8 8) u20 20),Z257,Z257⟩,⟨Z1440,Z6082,Z1440,Z1440⟩,(R u45 Z2385 45),Z3500⟩,⟨⟨(R u76 Z501 76),Z5141,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1564 29),Z6495,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2612 113),Z3708⟩,⟨⟨Z923,(R Z5318 u20 20),Z923,Z923⟩,⟨Z1940,Z7545,Z1940,Z1940⟩,(R u124 Z2985 124),(R Z4007 u8 8)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4519,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1292 93),Z5733,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R Z2237 u108 108),(R u120 Z3305 120)⟩,⟨⟨Z289,(R Z4827 u8 8),Z289,Z289⟩,⟨(R u124 (R u76 Z1458 76) 124),Z6154,(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,(R u16 Z2455 16),Z3545⟩,⟨⟨(R Z564 u79 79),(R (R Z5201 u20 20) u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1624,Z6582,Z1624,Z1624⟩,Z2734,Z3758⟩,⟨⟨Z979,(R Z5372 u20 20),Z979,Z979⟩,Z1974,(R u124 Z3033 124),Z4136⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4655,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1348,Z5855,Z1348,Z1348⟩,(R u109 Z2316 109),Z3352⟩,⟨⟨(R Z347 u79 79),(R Z4871 u8 8),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u93 Z1490 93),Z6350,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2513 113),Z3594⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5236 u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1712,Z6674,Z1712,Z1712⟩,Z2787,Z3830⟩,⟨⟨(R u29 Z1044 29),Z5457,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u120 (R u100 Z2068 100) 120),(R u124 (R (R Z3104 u108 108) u116 116) 124),(R Z4195 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4294 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1143 u88 88),Z5541,(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2152,Z3211⟩,⟨⟨(R u100 Z186 100),(R (R Z4771 u8 8) u79 79),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1396,Z6030,Z1396,Z1396⟩,(R u45 Z2338 45),Z3462⟩,⟨⟨Z459,(R Z5077 u20 20),Z459,Z459⟩,⟨(R u93 Z1529 93),(R Z6450 u88 88),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2557 113),Z3671⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5283 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z7382 u108 108),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,(R u113 Z2921 113),Z3887⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4388,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1198 u88 88),Z5675,(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2196,(R u124 Z3291 124)⟩,⟨⟨(R Z269 u8 8),(R Z4799 u8 8),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u124 Z1446 124),Z6102,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u45 Z2395 45),Z3527⟩,⟨⟨Z512,Z5147,Z512,Z512⟩,⟨(R u29 Z1568 29),Z6534,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2616 113),Z3718⟩,⟨⟨Z927,(R Z5333 u20 20),Z927,Z927⟩,⟨Z1947,Z7761,Z1947,Z1947⟩,Z2997,(R Z4016 u8 8)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4534,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1309,Z5741,Z1309,Z1309⟩,Z2243,(R u120 Z3310 120)⟩,⟨⟨Z294,(R Z4836 u8 8),Z294,Z294⟩,⟨(R u29 Z1473 29),Z6198,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R Z2485 u80 80),Z3563⟩,⟨⟨(R u76 Z605 76),(R Z5208 u79 79),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1655 u80 80),Z6610,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u120 Z2763 120),Z3763⟩,⟨⟨Z985,(R Z5410 u20 20),Z985,Z985⟩,(R u39 Z1983 39),Z3042,Z4155⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z4687,(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨Z1356,Z5958,Z1356,Z1356⟩,(R u109 Z2321 109),Z3359⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4896 u8 8),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1496 93),Z6368,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2517 113),Z3614⟩,⟨⟨(R u16 Z683 16),(R Z5242 u79 79),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R Z1735 u36 36),Z6798,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u120 Z2815 120),Z3866⟩,⟨⟨(R u93 Z1083 93),Z5463,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u120 (R u100 Z2073 100) 120),(R u45 (R u29 Z3125 29) 45),(R Z4219 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4323,Z35,Z35⟩,⟨Z1154,Z5579,Z1154,Z1154⟩,Z2159,Z3244⟩,⟨⟨(R u1 Z206 1),(R (R Z4777 u8 8) u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1407,Z6050,Z1407,Z1407⟩,(R u109 Z2360 109),Z3467⟩,⟨⟨(R u76 Z486 76),Z5097,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1533 93),(R Z6462 u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2577 49),Z3677⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5296 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z7514,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,Z2942,(R (R Z3988 u8 8) u20 20)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4427,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5701,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,Z2204,(R u124 Z3296 124)⟩,⟨⟨Z277,(R Z4808 u8 8),Z277,Z277⟩,⟨Z1450,Z6130,Z1450,Z1450⟩,(R u109 Z2409 109),Z3533⟩,⟨⟨(R Z533 u12 12),Z5186,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1583 93),(R Z6542 u108 108),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R (R (R Z2651 u20 20) u36 36) u56 56),Z3729⟩,⟨⟨Z936,(R Z5352 u20 20),Z936,Z936⟩,⟨Z1957,Z7811,Z1957,Z1957⟩,(R Z3020 u60 60),(R Z4032 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4551,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1321,Z5752,Z1321,Z1321⟩,(R u45 Z2297 45),Z3320⟩,⟨⟨Z298,(R Z4847 u8 8),Z298,Z298⟩,⟨(R u29 Z1479 29),Z6218,(R u29 Z1479 29),(R u29 Z1479 29)⟩,(R u49 Z2492 49),Z3572⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z5217 u79 79),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6634 u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u120 Z2772 120),Z3795⟩,⟨⟨Z1023,Z5422,Z1023,Z1023⟩,(R u39 Z1995 39),(R u124 Z3082 124),Z4170⟩⟩,⟨⟨⟨(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),Z4731,(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36)⟩,⟨Z1368,Z5978,Z1368,Z1368⟩,(R u109 Z2325 109),Z3401⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z5058 u79 79),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1501 29),(R Z6378 u116 116),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2524 49),Z3620⟩,⟨⟨(R Z719 u80 80),(R Z5252 u79 79),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1763,(R Z6971 u88 88),Z1763,Z1763⟩,(R u120 Z2822 120),Z3875⟩,⟨⟨Z1107,Z5494,Z1107,Z1107⟩,Z2083,(R u109 (R u93 Z3151 93) 109),(R Z4234 u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21120 ok21120)
