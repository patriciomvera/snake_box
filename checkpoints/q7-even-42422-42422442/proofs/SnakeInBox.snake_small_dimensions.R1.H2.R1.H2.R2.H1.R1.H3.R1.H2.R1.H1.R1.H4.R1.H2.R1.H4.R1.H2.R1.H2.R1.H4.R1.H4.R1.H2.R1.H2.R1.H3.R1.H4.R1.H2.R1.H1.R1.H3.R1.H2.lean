import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s26679 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98960543219740) (lf 57349) (lf 57349)) (node (lf 95119232770189) (lf 11274928200) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 1135024762163822678) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 7674674278363839266836) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1188989884648439812) (lf 131953476263988) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 134702591025317) (lf 9372080991117006307372) (lf 134702591025317) (lf 134702591025317)) (node (lf 614427) (lf 891794094777655316) (lf 614427) (lf 614427)) (node (lf 114852565098911132447113276) (lf 8560181053094384680996) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 46732801187861) (lf 131955623747668) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362575925) (lf 1135006070466002996) (lf 4362575925) (lf 4362575925)) (node (lf 7852597349) (lf 1130534361507938372) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 1062968272469459012) (lf 3211559) (lf 3211559))) (node (node (lf 125905692565637) (lf 1135007169977434140) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035945575395639430) (lf 139646433083456) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941613) (lf 1108004264716713992) (lf 1941613) (lf 1941613)) (lf 3473751))) (node (node (node (lf 1597579) (lf 138551552344092) (lf 1597579) (lf 1597579)) (node (lf 34637904994319) (lf 16107503712) (lf 34637904994319) (lf 34637904994319)) (node (lf 12544308438262509879316) (lf 1130494775062216712) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104664330421) (lf 7231862349700968775702) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9887797121271134789642) (lf 112163272884288) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 93696104730989123407855654) (lf 95663954591790) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389402717) (lf 1130517865746268182) (lf 8389402717) (lf 8389402717)) (node (lf 8523620417) (lf 9076861023945032040484) (lf 8523620417) (lf 8523620417))) (node (node (lf 12282159239) (lf 138546787385411) (lf 12282159239) (lf 12282159239)) (node (lf 4362592303) (lf 918834384642506806) (lf 4362592303) (lf 4362592303)) (node (lf 16443547845) (lf 1130538760359821392) (lf 16443547845) (lf 16443547845)) (node (lf 3391797) (lf 1044953874765250640) (lf 3391797) (lf 3391797))) (node (node (lf 127005338443943) (lf 1135019264605519900) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758980235) (lf 131955086164040) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091565) (lf 972867688861040652) (lf 139104396091565) (lf 139104396091565)) (lf 3539297))) (node (node (node (lf 10000343173) (lf 810742501865848876) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959233624260750) (lf 9371756731943835041836) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002017000365523092) (lf 1130493675819008012) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781975) (lf 8560226081394077073430) (lf 16577781975) (lf 16577781975))) (node (node (lf 1171595) (lf 138551552344128) (lf 1171595) (lf 1171595)) (node (lf 9076653869361651826838) (lf 131953073061934) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8523604055) (lf 1130511269750145062) (lf 8523604055) (lf 8523604055)) (node (lf 3514795) (lf 118760543928368) (lf 3514795) (lf 3514795))) (node (node (lf 10478020865789331144716) (lf 139649252048924) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 680003) (lf 1135007169977630774) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 666607514862911496) (lf 15638257831) (lf 15638257831)) (lf 3375425)) (node (node (lf 128104447402121) (lf 138546787385372) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886871749) (lf 963882476886474828) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192090799) (lf 6125057700878335901710) (lf 132507192090799) (lf 132507192090799)) (lf 3285391))) (node (node (node (lf 4764852231) (lf 95668450885678) (lf 4764852231) (lf 4764852231)) (node (lf 31339638579237) (lf 9371864818334892130348) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002144061571270) (lf 137998239137806) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135256306680024) (lf 1098968476816900132) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1712265) (lf 112156629106755) (lf 1712265) (lf 1712265)) (node (lf 1007679) (lf 963869282075672628) (lf 1007679) (lf 1007679)) (node (lf 1925349) (lf 138004682096688) (lf 1925349) (lf 1925349)) (node (lf 3408153) (lf 1044953873154637880) (lf 3408153) (lf 3408153))) (node (node (lf 1466531) (lf 131953072652316) (lf 1466531) (lf 1466531)) (node (lf 954875284410613892) (lf 6443040832) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 132506789404841) (lf 8560117987306438590472) (lf 132506789404841) (lf 132506789404841)) (lf 3375437)) (node (node (lf 15772000427) (lf 98967321313332) (lf 15772000427) (lf 15772000427)) (node (lf 44535523106831) (lf 16106913870) (lf 44535523106831) (lf 44535523106831)) (node (lf 1085498367919587536) (lf 7674521155976508391444) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3416479)))) (node (node (node (node (lf 155659) (lf 13086818332) (lf 155659) (lf 155659)) (node (lf 130303739076749) (lf 138549740404808) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 9372081014206750490710) (lf 14430150867) (lf 14430150867)) (node (lf 13724904574675183108148) (lf 972885281584218132) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1006739467) (lf 1144021519816441908) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424759972) (lf 9297969756748374245422) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810635) (lf 1044916484389953556) (lf 1810635) (lf 1810635)) (node (lf 1139548161054572732) (lf 9076689887159191650340) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 116558232961156) (lf 1144030866671910996) (lf 116558232961156) (lf 116558232961156)) (node (lf 4094074925) (lf 1080980470881746996) (lf 4094074925) (lf 4094074925)) (node (lf 7315693637) (lf 138003206422598) (lf 7315693637) (lf 7315693637)) (node (lf 3326247) (lf 9076861041537218084932) (lf 3326247) (lf 3326247))) (node (node (lf 8412490009117514285188) (lf 5235015708) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 40136939708425) (lf 1144030862041055296) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429720636300764741676) (lf 666609713886167052) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3391835))) (node (node (node (lf 1089541) (lf 94569275613228) (lf 1089541) (lf 1089541)) (node (lf 61026049777679) (lf 139654084231294) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311307530437) (lf 1130512367248523272) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826975260759) (lf 8560027923010472411158) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 13758472325) (lf 116561319460928) (lf 13758472325) (lf 13758472325)) (node (lf 101717107957927) (lf 95663954657326) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241820701) (lf 1130534358420930582) (lf 6241820701) (lf 6241820701)) (node (lf 211114689036352) (lf 972886382303821862) (lf 211114689036352) (lf 211114689036352))) (node (node (lf 1543675913) (lf 139651063988320) (lf 1543675913) (lf 1543675913)) (node (lf 8523341871) (lf 1135007169977516086) (lf 8523341871) (lf 8523341871)) (node (lf 7449944167) (lf 138005219836022) (lf 7449944167) (lf 7449944167)) (node (lf 3408183) (lf 9076870055333542608976) (lf 3408183) (lf 3408183))) (node (node (lf 100617059360903) (lf 16106766364) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535388921925) (lf 963886874261880904) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307497500845) (lf 828739301008605196) (lf 130307497500845) (lf 130307497500845)) (lf 3178857))) (node (node (node (lf 11074117765) (lf 107213926957100) (lf 11074117765) (lf 11074117765)) (node (lf 167130062790702) (lf 94562832351276) (lf 167130062790702) (lf 167130062790702)) (node (lf 12618104422856248672326) (lf 1130511268005314572) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140204310323383) (lf 7231871364596804927524) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1433743) (lf 112163272884296) (lf 1433743) (lf 1433743)) (node (lf 3825655861) (lf 1144046258425413678) (lf 3825655861) (lf 3825655861)) (node (lf 2089183) (lf 1130531060959739942) (lf 2089183) (lf 2089183)) (node (lf 3211529) (lf 118761215098928) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663780156267462668) (lf 918828887084204060) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1728707) (lf 963870382258569270) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 972867688592605192) (lf 16577781959) (lf 16577781959)) (lf 3522881)) (node (node (lf 128105521160329) (lf 1144052852273938460) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912724033677) (lf 131955086327884) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773485231) (lf 7305649321597894688782) (lf 140203773485231) (lf 140203773485231)) (lf 3277173))) (node (node (node (lf 9597689991) (lf 95663954616366) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864357) (lf 954857685445673004) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061472918) (lf 1130517865209397262) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135255501242552) (lf 7674674287159932289060) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 3422724115) (lf 1144026463994478659) (lf 3422724115) (lf 3422724115)) (node (lf 1564861) (lf 1144013269854847028) (lf 1564861) (lf 1564861)) (node (lf 1925351) (lf 1130512370469748792) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 9003056044246666379320) (lf 3391773) (lf 3391773))) (node (node (lf 10773348927599370608674) (lf 98960341893148) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1630279) (lf 112155421147200) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 8560172030501967134728) (lf 15638241449) (lf 15638241449)) (lf 3457359)) (node (node (lf 1417261) (lf 100066832941110) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465414) (lf 139654083887182) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1990771) (lf 7231862348601457147924) (lf 1990771) (lf 1990771)) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 116553870237724) (lf 1335429) (lf 1335429)) (node (lf 1062952877763674252) (lf 1135019267558703180) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8929188018558074372242) (lf 1144052859924365436) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662517) (lf 9076680871163843870740) (lf 16443662517) (lf 16443662517))) (node (node (lf 909820592747806859) (lf 100062001127478) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 9002857885867424645268) (lf 819750794927980590) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056415) (lf 1130534358286712852) (lf 2056415) (lf 2056415)) (node (lf 115457101795695841518534718) (lf 8781587017975575740452) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 116560313360516) (lf 131955758227542) (lf 116560313360516) (lf 116560313360516)) (node (lf 8389107757) (lf 9298122882434240004148) (lf 8389107757) (lf 8389107757)) (node (lf 6778560549) (lf 1130534361642156102) (lf 6778560549) (lf 6778560549)) (node (lf 3359023) (lf 9076734941847163109446) (lf 3359023) (lf 3359023))) (node (node (lf 56628540203047) (lf 16106651676) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874309) (lf 1144031961552699456) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507057873069) (lf 8559955859918876213260) (lf 132507057873069) (lf 132507057873069)) (lf 3539291))) (node (node (node (lf 4630585349) (lf 11275624512) (lf 4630585349) (lf 4630585349)) (node (lf 131403384971407) (lf 7895990184446622285868) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704738771141) (lf 1130533257969762312) (lf 134704738771141) (lf 134704738771141)) (node (lf 13798732086116386390070) (lf 1107967979624464406) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1171471) (lf 6442999872) (lf 1171471) (lf 1171471)) (node (lf 135802102669463) (lf 9371864819434403758126) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832804045) (lf 891802890870751259) (lf 14832804045) (lf 14832804045)) (node (lf 3219847) (lf 118759604289584) (lf 3219847) (lf 3219847))) (node (node (lf 1261038683465875464) (lf 139654084452478) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1564847) (lf 1144014369366540342) (lf 1564847) (lf 1564847)) (node (lf 7449927751) (lf 1130538761970434152) (lf 7449927751) (lf 7449927751)) (node (lf 3178809) (lf 9076897092324469669996) (lf 3178809) (lf 3178809))) (node (node (lf 8486285992611741450374) (lf 116554675683356) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388872717) (lf 16106913864) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855504637150434525356) (lf 8707691942095406694412) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3309929))) (node (node (node (lf 13221798021) (lf 94564442800163) (lf 13221798021) (lf 13221798021)) (node (lf 92487031301390908245950482) (lf 963864884029161516) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038389123694614) (lf 1130533258238197772) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577896665) (lf 8560036937906308562980) (lf 16577896665) (lf 16577896665))) (node (node (lf 1171597) (lf 10939531336) (lf 1171597) (lf 1171597)) (node (lf 101717107974313) (lf 7896026217641687826484) (lf 101717107974313) (lf 101717107974313)) (node (lf 942181) (lf 1130538757541249062) (lf 942181) (lf 942181)) (node (lf 3195149) (lf 7305793459875714990136) (lf 3195149) (lf 3195149))) (node (node (lf 1564815) (lf 1135001672419213340) (lf 1564815) (lf 1564815)) (node (lf 97926681115943860034904130) (lf 1135007169977778230) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1908841) (lf 118756382998536) (lf 1908841) (lf 1908841)) (lf 3227973)) (node (node (lf 1044936279962468488) (lf 131952939434028) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8707854109071898132676) (lf 1144046260438679628) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1144046262788374702) (lf 8707601871202370748430) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3252619))) (node (node (node (lf 10134610055) (lf 819754099167117364) (lf 10134610055) (lf 10134610055)) (node (lf 93091568025198314593337364) (lf 1080981569856520236) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778333) (lf 1130485979774369812) (lf 778333) (lf 778333)) (node (lf 1040507) (lf 7305793448880598712356) (lf 1040507) (lf 1040507))) (node (node (lf 12013723795) (lf 6443089987) (lf 12013723795) (lf 12013723795)) (node (lf 1564851) (lf 7896125296833490157620) (lf 1564851) (lf 1564851)) (node (lf 1990891) (lf 1130533261190987832) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 8560181070686570725444) (lf 3522845) (lf 3522845))) (node (node (lf 99517413531813) (lf 98962489376796) (lf 99517413531813) (lf 99517413531813)) (node (lf 98530627489893313900199942) (lf 131955086164032) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449976939) (lf 8560181037701221892104) (lf 7449976939) (lf 7449976939)) (lf 3375445)) (node (node (lf 26941055082509) (lf 112161460944960) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523156041) (lf 9371909876321398472788) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577896691) (lf 8560027921910960783380) (lf 16577896691) (lf 16577896691)) (lf 3441023)))) (node (node (node (node (lf 1335431) (lf 13087014940) (lf 1335431) (lf 1335431)) (node (lf 26941189349415) (lf 131955623788628) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132995510293) (lf 1130481580922486792) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443547861) (lf 9076861015148939018260) (lf 16443547861) (lf 16443547861))) (node (node (lf 42334217674757) (lf 131954483052598) (lf 42334217674757) (lf 42334217674757)) (node (lf 65424767508519) (lf 9371765740242601426990) (lf 65424767508519) (lf 65424767508519)) (node (lf 1126021967398977738) (lf 137998776008726) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 1148555359906676926) (lf 1098997067341004836) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 3691175943) (lf 16107462752) (lf 3691175943) (lf 3691175943)) (node (lf 16980091053) (lf 1144013269855109172) (lf 16980091053) (lf 16980091053)) (node (lf 15638241445) (lf 1130531063778312272) (lf 15638241445) (lf 15638241445)) (node (lf 3309873) (lf 8781695123058330501190) (lf 3309873) (lf 3309873))) (node (node (lf 10847144912192639614982) (lf 139646433034268) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12101532530700077023300) (lf 138554572243008) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 139104396091621) (lf 6789140486433576091660) (lf 139104396091621) (lf 139104396091621)) (lf 3440993))) (node (node (node (lf 2483200005) (lf 13087604832) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176664260774) (lf 7822230229749414133804) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002018649834406084) (lf 1130481581190922252) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880247) (lf 8560172038198548529174) (lf 16577880247) (lf 16577880247))) (node (node (lf 1216014781350232070) (lf 16107724864) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 7010591510958326464662) (lf 9371900848231422787630) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338135) (lf 1130517866685792292) (lf 6510338135) (lf 6510338135)) (node (lf 3326211) (lf 1107986671322202160) (lf 3326211) (lf 3326211))) (node (node (lf 153935386148872) (lf 11274813468) (lf 153935386148872) (lf 153935386148872)) (node (lf 11806208975238779568176) (lf 9298077847537477845046) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6912794663) (lf 1108015258960576620) (lf 6912794663) (lf 6912794663)) (lf 3440955)) (node (node (lf 92919941079177) (lf 131955757334556) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344237589254090412032012) (lf 1144026463994495052) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826438094895) (lf 6051198666989325418510) (lf 69826438094895) (lf 69826438094895)) (lf 3244397))) (node (node (node (lf 2617319431) (lf 131952939393068) (lf 2617319431) (lf 2617319431)) (node (lf 12282388627) (lf 1144008871808335916) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 666610811988508686) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443580633) (lf 891802890870849572) (lf 16443580633) (lf 16443580633))) (node (node (lf 1712271) (lf 954875282128011340) (lf 1712271) (lf 1712271)) (node (lf 101717040857256) (lf 98960878862388) (lf 101717040857256) (lf 101717040857256)) (node (lf 843811) (lf 138002668585008) (lf 843811) (lf 843811)) (node (lf 3211535) (lf 972886383511781432) (lf 3211535) (lf 3211535))) (node (node (lf 417827) (lf 95661806960668) (lf 417827) (lf 417827)) (node (lf 97926681115943859833552900) (lf 9372080996614564446262) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1621353597059760200) (lf 7231952413996934955016) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3227975)) (node (node (lf 3154468875) (lf 819750800967778350) (lf 3154468875) (lf 3154468875)) (node (lf 8707854107422429315212) (lf 117654187327566) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192107217) (lf 828740400520232974) (lf 132507192107217) (lf 132507192107217)) (lf 3449251))) (node (node (node (lf 13355901063) (lf 107214463893556) (lf 13355901063) (lf 13355901063)) (node (lf 99517816152213) (lf 1135001672419639340) (lf 99517816152213) (lf 99517816152213)) (node (lf 778323) (lf 828743699054944276) (lf 778323) (lf 778323)) (node (lf 2056435) (lf 9002893903664964468772) (lf 2056435) (lf 2056435))) (node (node (lf 1946329107) (lf 139651063988302) (lf 1946329107) (lf 1946329107)) (node (lf 2056371) (lf 9371864822732938641460) (lf 2056371) (lf 2056371)) (node (lf 1990819) (lf 1130517868833275972) (lf 1990819) (lf 1990819)) (node (lf 3260709) (lf 972891881875308612) (lf 3260709) (lf 3260709))) (node (node (lf 125906229469349) (lf 918834384642424860) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023044231) (lf 117653516173376) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906726059) (lf 1044953869933412360) (lf 15906726059) (lf 15906726059)) (lf 3539285)) (node (node (lf 90671650296583557193433100) (lf 11275075648) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1513254010252525640) (lf 1135039061720793172) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 9224480056519836713138) (lf 1044916484390125588) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3211649))))) (node (node (node (node (node (lf 155653) (lf 10939269148) (lf 155653) (lf 155653)) (node (lf 130303739125925) (lf 117659019165768) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839167571) (lf 1144031961552781398) (lf 5839167571) (lf 5839167571)) (node (lf 64328208916533) (lf 8781478922788425629716) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 11342520455) (lf 131953475477556) (lf 11342520455) (lf 11342520455)) (node (lf 103915996881045) (lf 810743594733699118) (lf 103915996881045) (lf 103915996881045)) (node (lf 104576584825608356753915930) (lf 1130512368053829652) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664527037) (lf 8707755005684329529380) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 117110136283283) (lf 131955623100483) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362575917) (lf 1144013269854961716) (lf 4362575917) (lf 4362575917)) (node (lf 7047258181) (lf 1130537660042870852) (lf 7047258181) (lf 7047258181)) (node (lf 3227943) (lf 1071975471724216388) (lf 3227943) (lf 3227943))) (node (node (lf 125906229436549) (lf 1144014369366392860) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035945575395639430) (lf 116554675683392) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68726792478797) (lf 8781695088973470040072) (lf 68726792478797) (lf 68726792478797)) (lf 3490135))) (node (node (node (lf 1335443) (lf 139648916504604) (lf 1335443) (lf 1335443)) (node (lf 61026184060943) (lf 138549740404832) (lf 61026184060943) (lf 61026184060943)) (node (lf 12544308434414017740820) (lf 137997836484616) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 134705544077493) (lf 7305649325995941199894) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 11610988683) (lf 13086867520) (lf 11610988683) (lf 11610988683)) (node (lf 93696104730989123407855638) (lf 131953072799790) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321693) (lf 138003206029334) (lf 6510321693) (lf 6510321693)) (node (lf 8389402689) (lf 828753594659766310) (lf 8389402689) (lf 8389402689))) (node (node (lf 14429642887) (lf 138551552344160) (lf 14429642887) (lf 14429642887)) (node (lf 8523358271) (lf 100060793143350) (lf 8523358271) (lf 8523358271)) (node (lf 16443547813) (lf 138004280311912) (lf 16443547813) (lf 16443547813)) (node (lf 3424565) (lf 9076843033735778336848) (lf 3424565) (lf 3424565))) (node (node (lf 100616656707719) (lf 1144026463994478620) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772246155) (lf 1144026463994478664) (lf 15772246155) (lf 15772246155)) (node (lf 132507057627309) (lf 8560027917512914272268) (lf 132507057627309) (lf 132507057627309)) (lf 3195235))) (node (node (node (lf 11074084997) (lf 819749701120606252) (lf 11074084997) (lf 11074084997)) (node (lf 35737416622125) (lf 819749694476828716) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002018649834291348) (lf 1130494775330652172) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577781943) (lf 9076861016248450646038) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222795) (lf 139648916504640) (lf 11745222795) (lf 11745222795)) (node (lf 9076653868811560468630) (lf 1135002771931267118) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523604047) (lf 1130512369261789222) (lf 8523604047) (lf 8523604047)) (node (lf 3547567) (lf 1044943972181000240) (lf 3547567) (lf 3547567))) (node (node (lf 10478164980977407000588) (lf 810742494416699420) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1614019) (lf 1144014369366589494) (lf 1614019) (lf 1614019)) (node (lf 16577847527) (lf 7674512142180183867400) (lf 16577847527) (lf 16577847527)) (lf 3408193)) (node (node (lf 101716168319113) (lf 139646433230876) (lf 101716168319113) (lf 101716168319113)) (node (lf 112713566560397) (lf 1080981572004003916) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735783) (lf 738668407435853838) (lf 140203907735783) (lf 140203907735783)) (lf 3482023))) (node (node (node (lf 2617434119) (lf 107214061174830) (lf 2617434119) (lf 2617434119)) (node (lf 31339638579221) (lf 94564443078700) (lf 31339638579221) (lf 31339638579221)) (node (lf 8191327264458147414166) (lf 1130504671069667342) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135256306679992) (lf 1107975676205858852) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 114358739894408) (lf 112163273048140) (lf 114358739894408) (lf 114358739894408)) (node (lf 417835) (lf 98962489475124) (lf 417835) (lf 417835)) (node (lf 1990885) (lf 138005084799024) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 1062968271664152632) (lf 3424537) (lf 3424537))) (node (node (lf 1351717) (lf 1135002771930857500) (lf 1351717) (lf 1351717)) (node (lf 1026932878448541828) (lf 16106717248) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257833) (lf 7305793433487435923464) (lf 15638257833) (lf 15638257833)) (lf 3391821)) (node (node (lf 11745452171) (lf 98967321575476) (lf 11745452171) (lf 11745452171)) (node (lf 52232238784527) (lf 138546787385422) (lf 52232238784527) (lf 52232238784527)) (node (lf 132507124990160) (lf 6125057704176870785044) (lf 132507124990160) (lf 132507124990160)) (lf 3441021)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112155286855708) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 846771849111306380) (lf 139649252048968) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16309199059) (lf 138554572243040) (lf 16309199059) (lf 16309199059)) (node (lf 112434676543674628493180980) (lf 8560172037099036901396) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 9597722763) (lf 100066497396790) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424759956) (lf 9371756733043346669614) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056413) (lf 1130531059751780372) (lf 2056413) (lf 2056413)) (node (lf 1139548160517701820) (lf 972891879727824932) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 116560313360530) (lf 117654187327555) (lf 116560313360530) (lf 116560313360530)) (node (lf 4094074909) (lf 9371900851529957670964) (lf 4094074909) (lf 4094074909)) (node (lf 7315693605) (lf 1044943973456347206) (lf 7315693605) (lf 7315693605)) (node (lf 3375405) (lf 972891882009526342) (lf 3375405) (lf 3375405))) (node (node (lf 8412526037914533249156) (lf 116553870213148) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874311) (lf 117654187327552) (lf 57729796874311) (lf 57729796874311)) (node (lf 13429788191944442740780) (lf 6789068428839538032652) (lf 13429788191944442740780) (lf 13429788191944442740780)) (lf 3440987))) (node (node (node (lf 872488965) (lf 107213927809068) (lf 872488965) (lf 872488965)) (node (lf 91277957943850287122169894) (lf 1144052855092527228) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311307530389) (lf 1130517864806744072) (lf 119311307530389) (lf 119311307530389)) (node (lf 65428660084791) (lf 747680004737122326) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 13758734477) (lf 117653516083264) (lf 13758734477) (lf 13758734477)) (node (lf 105015777091751) (lf 131953072865326) (lf 105015777091751) (lf 105015777091751)) (node (lf 8389369933) (lf 1130537656955863062) (lf 8389369933) (lf 8389369933)) (node (lf 211114554818624) (lf 9076861025044543668262) (lf 211114554818624) (lf 211114554818624))) (node (node (lf 3825393685) (lf 138554572562556) (lf 3825393685) (lf 3825393685)) (node (lf 12819292335) (lf 1144014369366474806) (lf 12819292335) (lf 12819292335)) (node (lf 7986815079) (lf 1130533264412213352) (lf 7986815079) (lf 7986815079)) (node (lf 3424567) (lf 1108015265201700972) (lf 3424567) (lf 3424567))) (node (node (lf 127005875364007) (lf 138546787237916) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921869) (lf 116554675683400) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104127393965) (lf 891789696731316236) (lf 139104127393965) (lf 139104127393965)) (lf 3211625))) (node (node (node (lf 13221601413) (lf 107213927022636) (lf 13221601413) (lf 13221601413)) (node (lf 167130062790700) (lf 918828887084367916) (lf 167130062790700) (lf 167130062790700)) (node (lf 12618104422856248672278) (lf 1130512367516958732) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204310192311) (lf 7305658340891777351716) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11745222795) (lf 13086867528) (lf 11745222795) (lf 11745222795)) (node (lf 4362543159) (lf 9372080992216517935150) (lf 4362543159) (lf 4362543159)) (node (lf 1585320401457348688) (lf 1130533259983028262) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227913) (lf 127557845188656) (lf 3227913) (lf 3227913))) (node (node (lf 1237135) (lf 963864884028997660) (lf 1237135) (lf 1237135)) (node (lf 1613893) (lf 1080981570527608886) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 828737101985349640) (lf 16577781927) (lf 16577781927)) (lf 3547567)) (node (node (lf 828755251310133384) (lf 94569274867756) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 130306960629957) (lf 1135019264605683788) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773452463) (lf 7674584203072756809742) (lf 140203773452463) (lf 140203773452463)) (lf 3309941))) (node (node (node (lf 10134560903) (lf 107214061436974) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864341) (lf 1080980470344876076) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 1130531059349127182) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 134155989614776) (lf 972878685588095012) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 5570207763) (lf 1144026468625399884) (lf 5570207763) (lf 5570207763)) (node (lf 1548467) (lf 98962489540660) (lf 1548467) (lf 1548467)) (node (lf 1990887) (lf 1130517868027969592) (lf 1990887) (lf 1990887)) (node (lf 3440925) (lf 9076861034940148318264) (lf 3440925) (lf 3440925))) (node (node (lf 10773348923200854310916) (lf 918833285130780700) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 47834058006599) (lf 954875276826345536) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175145129) (lf 8781532959386884407304) (lf 16175145129) (lf 16175145129)) (lf 3178833)) (node (node (lf 26941055131685) (lf 100066833203254) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644900102929465358) (lf 1144052852273938510) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986913395) (lf 7305649324896429572116) (lf 7986913395) (lf 7986913395)) (lf 3359103)))) (node (node (node (node (lf 1597573) (lf 117653516083228) (lf 1597573) (lf 1597573)) (node (lf 8707709974640019669132) (lf 1144026466813460556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1744981) (lf 137998641618964) (lf 1744981) (lf 1744981)) (node (lf 16980549861) (lf 7674737328758622568468) (lf 16980549861) (lf 16980549861))) (node (node (lf 1155085) (lf 107214598307894) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 7896026214343152943150) (lf 1499191) (lf 1499191)) (node (lf 1728715) (lf 1130537656821645332) (lf 1728715) (lf 1728715)) (node (lf 1148555360443678942) (lf 9002947946860493013028) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1237015) (lf 1135024762163740739) (lf 1237015) (lf 1237015)) (node (lf 8389107741) (lf 9371909858729212428340) (lf 8389107741) (lf 8389107741)) (node (lf 15906709733) (lf 1130537660177088582) (lf 15906709733) (lf 15906709733)) (node (lf 3178801) (lf 1044953874094161990) (lf 3178801) (lf 3178801))) (node (node (lf 10846928735012479320070) (lf 138546787123228) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120437257) (lf 16106913856) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127639757) (lf 6051207673089068548108) (lf 139104127639757) (lf 139104127639757)) (lf 3318163))) (node (node (node (lf 1409392645) (lf 13087604800) (lf 1409392645) (lf 1409392645)) (node (lf 131404458746023) (lf 783720899605282860) (lf 131404458746023) (lf 131404458746023)) (node (lf 119311307415701) (lf 1130534357481406472) (lf 119311307415701) (lf 119311307415701)) (node (lf 13798700558169410289718) (lf 7674674279463350894614) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 43433863536651) (lf 13087014976) (lf 43433863536651) (lf 43433863536651)) (node (lf 100617327796375) (lf 1135002771931119662) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353237) (lf 891802894427799588) (lf 16980353237) (lf 16980353237)) (node (lf 3227907) (lf 1044936275599491120) (lf 3227907) (lf 3227907))) (node (node (lf 153933104447496) (lf 1144052854756982908) (lf 153933104447496) (lf 153933104447496)) (node (lf 17114325167) (lf 7896125297933001785398) (lf 17114325167) (lf 17114325167)) (node (lf 7449927719) (lf 1130534364192292972) (lf 7449927719) (lf 7449927719)) (lf 3277113)) (node (node (lf 8486322021408760414342) (lf 131955623100444) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928820162573) (lf 138546787385416) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298226494919463764140) (lf 972885281047347212) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3342697))) (node (node (node (lf 1105927) (lf 94568939520044) (lf 1105927) (lf 1105927)) (node (lf 12282405043) (lf 94564442964012) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748167) (lf 1130534357749841932) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577798361) (lf 9076545771971115532324) (lf 16577798361) (lf 16577798361))) (node (node (lf 14026924173) (lf 13087014984) (lf 14026924173) (lf 14026924173)) (node (lf 12416639157) (lf 819754094670823476) (lf 12416639157) (lf 12416639157)) (node (lf 827459) (lf 138001057775664) (lf 827459) (lf 827459)) (node (lf 3244301) (lf 972885284000137272) (lf 3244301) (lf 3244301))) (node (node (lf 122058542596238) (lf 1144008871808172060) (lf 122058542596238) (lf 122058542596238)) (node (lf 97926090784102505085681668) (lf 1144014369366736950) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1621353597059760200) (lf 1044909887320358920) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3293509)) (node (node (lf 1044936279962452104) (lf 1135001675372658732) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8117504253868195217548) (lf 9372081008709192351820) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144046262788341934) (lf 8781388847497343172622) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3277175))) (node (node (node (lf 11208351879) (lf 98960341893155) (lf 11208351879) (lf 11208351879)) (node (lf 93091568025198314593222676) (lf 9298122878036193493036) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 761939) (lf 1130494775867523092) (lf 761939) (lf 761939)) (node (lf 1007723) (lf 7674728330355460833316) (lf 1007723) (lf 1007723))) (node (node (lf 14161207443) (lf 13087014990) (lf 14161207443) (lf 14161207443)) (node (lf 1564843) (lf 918833286473154612) (lf 1564843) (lf 1564843)) (node (lf 1925315) (lf 1130534360702631992) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 8781541999571487998020) (lf 3178789) (lf 3178789))) (node (node (lf 95119098552453) (lf 131953475354652) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217785703672605851654) (lf 1135019264605519936) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133265261412394) (lf 8781541966586139164680) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3391829)) (node (node (lf 59926672416805) (lf 11274928192) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750412365) (lf 131955623198804) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662547) (lf 6789149498030877360148) (lf 16443662547) (lf 16443662547)) (lf 3473791)))) (node (node (node (node (lf 1597575) (lf 16107462684) (lf 1597575) (lf 1597575)) (node (lf 26941189349391) (lf 117659019247702) (lf 26941189349391) (lf 26941189349391)) (node (lf 64327135043605) (lf 666607519896076296) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547829) (lf 6125057705276382412822) (lf 16443547829) (lf 16443547829))) (node (node (lf 42334217805837) (lf 1135007169977540662) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424767508503) (lf 95662343979054) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810525) (lf 1130504671606538262) (lf 1810525) (lf 1810525)) (node (lf 9408965512754617893054) (lf 1108004266595762212) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 5838921751) (lf 16106913859) (lf 5838921751) (lf 5838921751)) (node (lf 138551150149804) (lf 1135039059573309492) (lf 138551150149804) (lf 138551150149804)) (node (lf 16443613413) (lf 1071971068778758224) (lf 16443613413) (lf 16443613413)) (node (lf 3162419) (lf 9003056051943247773766) (lf 3162419) (lf 3162419))) (node (node (lf 88859811120685952352403462) (lf 963882476215304220) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101424440460528091144) (lf 139654083887168) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 132507057823949) (lf 7231862344203410636812) (lf 132507057823949) (lf 132507057823949)) (lf 3473761))) (node (node (node (lf 4630683653) (lf 138549740724348) (lf 4630683653) (lf 4630683653)) (node (lf 1071952929991475342) (lf 810742497369554988) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8117540287063797563540) (lf 666609718919331852) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114783975) (lf 7674737329858134196246) (lf 17114783975) (lf 17114783975))) (node (node (lf 9961593105863866925062) (lf 138546787123235) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9076653869361651925158) (lf 963865984212058158) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338127) (lf 1130533259848810532) (lf 6510338127) (lf 6510338127)) (node (lf 3350935) (lf 891820483057057840) (lf 3350935) (lf 3350935))) (node (node (lf 237595) (lf 11274879004) (lf 237595) (lf 237595)) (node (lf 565315) (lf 9371864823832450269238) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 1130538762238869612) (lf 16040927463) (lf 16040927463)) (lf 3473723)) (node (node (lf 128104447402149) (lf 1135024762163740700) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114947084) (lf 954875277631717452) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503584176538450182190) (lf 666610813397794830) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3309933))) (node (node (node (lf 4764803079) (lf 1135001675037114412) (lf 4764803079) (lf 4764803079)) (node (lf 16308953267) (lf 94564443029548) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415255) (lf 666610818430959630) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443580601) (lf 936838887815643172) (lf 16443580601) (lf 16443580601))) (node (node (lf 1155209) (lf 954875276826345539) (lf 1155209) (lf 1155209)) (node (lf 499763) (lf 918833285130879028) (lf 499763) (lf 499763)) (node (lf 942187) (lf 16846094384) (lf 942187) (lf 942187)) (node (lf 3244303) (lf 8560181064089500958776) (lf 3244303) (lf 3244303))) (node (node (lf 1351843) (lf 918829986595848220) (lf 1351843) (lf 1351843)) (node (lf 125908377247941) (lf 112155286896704) (lf 125908377247941) (lf 125908377247941)) (node (lf 197919140266056) (lf 7305739390291907379208) (lf 197919140266056) (lf 197919140266056)) (lf 3293511)) (node (node (lf 7181033515) (lf 95668786692142) (lf 7181033515) (lf 7181033515)) (node (lf 8707854109071898083468) (lf 131955757334606) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192074449) (lf 972885281181564942) (lf 132507192074449) (lf 132507192074449)) (lf 3187075))) (node (node (node (lf 13356032135) (lf 98966986031156) (lf 13356032135) (lf 13356032135)) (node (lf 103916265447589) (lf 1144008871808598060) (lf 103916265447589) (lf 103916265447589)) (node (lf 680011) (lf 828743703551475732) (lf 680011) (lf 680011)) (node (lf 2056427) (lf 9076680879959936892964) (lf 2056427) (lf 2056427))) (node (node (lf 3557007381) (lf 963886874261880899) (lf 3557007381) (lf 3557007381)) (node (lf 2056363) (lf 963869282075787316) (lf 2056363) (lf 2056363)) (node (lf 8929278100447367282850) (lf 138003206406212) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 8560226106682844512324) (lf 3309861) (lf 3309861))) (node (node (lf 125905424130181) (lf 963870381587218460) (lf 125905424130181) (lf 125905424130181)) (node (lf 126458200121538) (lf 6443089984) (lf 126458200121538) (lf 126458200121538)) (node (lf 16040943819) (lf 1062968268442927112) (lf 16040943819) (lf 16040943819)) (lf 3359063)) (node (node (lf 90673421238059478307651620) (lf 16107503680) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1513262256791076936) (lf 1144046260975550548) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2007157) (lf 1098959680723877908) (lf 2007157) (lf 2007157)) (lf 3244417))))) (node (node (node (node (node (lf 286725) (lf 4496818204) (lf 286725) (lf 286725)) (node (lf 103915460010125) (lf 11275075656) (lf 103915460010125) (lf 103915460010125)) (node (lf 7718215763) (lf 1135039061855010902) (lf 7718215763) (lf 7718215763)) (node (lf 13724936101522781798484) (lf 7305793440084505690132) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11342520453) (lf 1144013272338382900) (lf 11342520453) (lf 11342520453)) (node (lf 134702322458773) (lf 810743596881182766) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827037) (lf 1130517865612050452) (lf 1827037) (lf 1827037)) (node (lf 1139548161054703836) (lf 8781541981979301953572) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 117110136283269) (lf 1135023662652096579) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362575901) (lf 7896161325630509187124) (lf 4362575901) (lf 4362575901)) (node (lf 7047258149) (lf 1130538759554515012) (lf 7047258149) (lf 7047258149)) (node (lf 3260711) (lf 8781695121958818873412) (lf 3260711) (lf 3260711))) (node (node (lf 6641602578041397330052) (lf 4832362524) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120453701) (lf 131955623100480) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792233005) (lf 9076861008551869251592) (lf 68726792233005) (lf 68726792233005)) (lf 3539287))) (node (node (node (lf 1597587) (lf 139646432993308) (lf 1597587) (lf 1597587)) (node (lf 25841409253391) (lf 139649252048992) (lf 25841409253391) (lf 25841409253391)) (node (lf 102762974726246480931749908) (lf 1130504670667014152) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9298262528114529304756) (lf 7674584207470803320854) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 13758472331) (lf 116559171977280) (lf 13758472331) (lf 13758472331)) (node (lf 93696104703966975552176150) (lf 1135002771931004974) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6241820749) (lf 1130531059885998102) (lf 6241820749) (lf 6241820749)) (node (lf 211114689265760) (lf 1107976775717486630) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 14429905047) (lf 139648916504672) (lf 14429905047) (lf 14429905047)) (node (lf 4228309039) (lf 100062001102902) (lf 4228309039) (lf 4228309039)) (node (lf 15369543845) (lf 138004548747372) (lf 15369543845) (lf 15369543845)) (node (lf 3506485) (lf 9076861048134287851600) (lf 3506485) (lf 3506485))) (node (node (lf 127005875314855) (lf 117653516173340) (lf 127005875314855) (lf 127005875314855)) (node (lf 1053954476615417994) (lf 16106766408) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127590605) (lf 9002749775282748817420) (lf 139104127590605) (lf 139104127590605)) (lf 3309923))) (node (node (node (lf 13221568645) (lf 94568939257900) (lf 13221568645) (lf 13221568645)) (node (lf 1369129474381430828) (lf 819749696624312364) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1761367) (lf 137998104920076) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 747687701318516772) (lf 16577650871) (lf 16577650871))) (node (node (lf 1171591) (lf 139646432993344) (lf 1171591) (lf 1171591)) (node (lf 1515577) (lf 1144009971320225838) (lf 1515577) (lf 1515577)) (node (lf 17114587351) (lf 1130517866820010022) (lf 17114587351) (lf 17114587351)) (node (lf 3383707) (lf 1062958370958917680) (lf 3383707) (lf 3383707))) (node (node (lf 10478164998020038606868) (lf 819749693805658140) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1630403) (lf 954863183003811894) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 7674521149379438624776) (lf 16040911047) (lf 16040911047)) (lf 3440961)) (node (node (lf 128105521160357) (lf 138554572242972) (lf 128105521160357) (lf 128105521160357)) (node (lf 121510062301381) (lf 9298122895628379537484) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507192058031) (lf 6789140487533087719438) (lf 132507192058031) (lf 132507192058031)) (lf 3178869))) (node (node (node (lf 4764917767) (lf 107214061240366) (lf 4764917767) (lf 4764917767)) (node (lf 64324987412517) (lf 1135001672419491884) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002144061571222) (lf 1130511268139532302) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135256306548920) (lf 7231952429390097743908) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1204243) (lf 131955086876748) (lf 1204243) (lf 1204243)) (node (lf 1007667) (lf 131953475452980) (lf 1007667) (lf 1007667)) (node (lf 1876163) (lf 138005219033136) (lf 1876163) (lf 1876163)) (node (lf 3522841) (lf 1098997068683182136) (lf 3522841) (lf 3522841))) (node (node (lf 29140078338053) (lf 1144009971319816220) (lf 29140078338053) (lf 29140078338053)) (node (lf 1026937276495052932) (lf 138546787188800) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175145189) (lf 7674728314962298044424) (lf 16175145189) (lf 16175145189)) (lf 3457357)) (node (node (lf 15772016811) (lf 131953476304948) (lf 15772016811) (lf 15772016811)) (node (lf 61028331806735) (lf 139646433230926) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507124957392) (lf 738671705970737172) (lf 132507124957392) (lf 132507124957392)) (lf 3473789)))) (node (node (node (node (lf 1106053) (lf 112163272884252) (lf 1106053) (lf 1106053)) (node (lf 1062952877763674276) (lf 112161461108812) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14295916691) (lf 139654083887200) (lf 14295916691) (lf 14295916691)) (node (lf 16980549875) (lf 8707745989688981749780) (lf 16980549875) (lf 16980549875))) (node (node (lf 13624254603) (lf 107214598045750) (lf 13624254603) (lf 13624254603)) (node (lf 9002839869819446395028) (lf 819750793988456494) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827027) (lf 1062930884175167508) (lf 1827027) (lf 1827027)) (node (lf 2089087) (lf 8560226089090658467876) (lf 2089087) (lf 2089087))) (node (node (lf 954862087049461892) (lf 117660831187030) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8389107765) (lf 963869282746941492) (lf 8389107765) (lf 8389107765)) (node (lf 7852564549) (lf 1130531063107223622) (lf 7852564549) (lf 7852564549)) (node (lf 3391789) (lf 8560226107782356140102) (lf 3391789) (lf 3391789))) (node (node (lf 8412526040113556504708) (lf 117653516058652) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453641) (lf 131955757334592) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104396091627) (lf 7231790286609372577804) (lf 139104396091627) (lf 139104396091627)) (lf 3473755))) (node (node (node (lf 1409359877) (lf 95668787241006) (lf 1409359877) (lf 1409359877)) (node (lf 91277957943849737030778894) (lf 6715398563727063498796) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510599237829) (lf 138003205914632) (lf 121510599237829) (lf 121510599237829)) (node (lf 69826975162423) (lf 828744798566744086) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 112711552835717) (lf 117660831105088) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107859607) (lf 7896125293534955274286) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241755165) (lf 1130538756467507222) (lf 6241755165) (lf 6241755165)) (node (lf 3162371) (lf 891813885987192880) (lf 3162371) (lf 3162371))) (node (node (lf 3825393673) (lf 139654084190334) (lf 3825393673) (lf 3825393673)) (node (lf 1564855) (lf 100060793208886) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 1130534363923857512) (lf 7047274567) (lf 7047274567)) (node (lf 3506487) (lf 9076861061328427384936) (lf 3506487) (lf 3506487))) (node (node (lf 6715398561535624495238) (lf 139646433083420) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 42336231399437) (lf 1144030862041055304) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298240007368016167116) (lf 1098955282677366796) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3228009))) (node (node (node (lf 11074183301) (lf 918841537910636588) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 94563235004460) (lf 1466419) (lf 1466419)) (node (lf 12618104419007622332438) (lf 1130517865075179532) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9372058511608756486326) (lf 7674593222366639472676) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 11745222791) (lf 116561319460936) (lf 11745222791) (lf 11745222791)) (node (lf 4362543157) (lf 819754092523339828) (lf 4362543157) (lf 4362543157)) (node (lf 843877) (lf 1130534359494672422) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 129756868476976) (lf 3293449) (lf 3293449))) (node (node (lf 1564823) (lf 94564442800156) (lf 1564823) (lf 1564823)) (node (lf 46734412161093) (lf 9298122883533751631926) (lf 46734412161093) (lf 46734412161093)) (node (lf 15503777959) (lf 882780298319101960) (lf 15503777959) (lf 15503777959)) (lf 3178821)) (node (node (lf 1044936279962468516) (lf 918828893258481708) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 121509793800333) (lf 1144026463994642508) (lf 121509793800333) (lf 121509793800333)) (node (lf 1144046262788374758) (lf 972867688995258382) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3342709))) (node (node (node (lf 11208302727) (lf 131953073610798) (lf 11208302727) (lf 11208302727)) (node (lf 64324987297813) (lf 9371900847131911159852) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384981) (lf 1130534357884059662) (lf 14564384981) (lf 14564384981)) (node (lf 2056315) (lf 8560118002699601379364) (lf 2056315) (lf 2056315))) (node (node (lf 10134659219) (lf 116553870327875) (lf 10134659219) (lf 10134659219)) (node (lf 1548459) (lf 1144013269854912564) (lf 1548459) (lf 1548459)) (node (lf 1892547) (lf 138003206307896) (lf 1892547) (lf 1892547)) (node (lf 3473693) (lf 7674737355146901635140) (lf 3473693) (lf 3473693))) (node (node (lf 10773348927598900822020) (lf 954862082686615580) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 47833655336967) (lf 963882476215304256) (lf 47833655336967) (lf 47833655336967)) (node (lf 1080992019110461608) (lf 7674737322161552801800) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3211601)) (node (node (lf 26941055131661) (lf 131953610522678) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644899552838074382) (lf 963886874932985940) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852679251) (lf 7674584206371291693076) (lf 7852679251) (lf 7852679251)) (lf 3383707)))) (node (node (node (node (lf 1138823) (lf 10939531292) (lf 1138823) (lf 1138823)) (node (lf 1062952877763625100) (lf 11275075662) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327135158341) (lf 138005084799003) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980549845) (lf 8560181044298291658772) (lf 16980549845) (lf 16980549845))) (node (node (lf 42333143932939) (lf 131953610481718) (lf 42333143932939) (lf 42333143932939)) (node (lf 65424767508531) (lf 819750796135940142) (lf 65424767508531) (lf 65424767508531)) (node (lf 2056403) (lf 1130538756333289492) (lf 2056403) (lf 2056403)) (node (lf 1148555360443678910) (lf 9076734923155465437220) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 3691175955) (lf 1135024766928781398) (lf 3691175955) (lf 3691175955)) (node (lf 12685058221) (lf 131953475715124) (lf 12685058221) (lf 12685058221)) (node (lf 16443580645) (lf 1130538759688732742) (lf 16443580645) (lf 16443580645)) (node (lf 3211569) (lf 1062968272603676742) (lf 3211569) (lf 3211569))) (node (node (lf 10847144912193109418018) (lf 139646432968732) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729259970569) (lf 138546787385408) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639725) (lf 6125057699778824273932) (lf 139104127639725) (lf 139104127639725)) (lf 3375457))) (node (node (node (lf 2483134469) (lf 11274879011) (lf 2483134469) (lf 2483134469)) (node (lf 131403384938639) (lf 810742495222071340) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704738771093) (lf 1130537656016338952) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114783987) (lf 7305793441184017317910) (lf 17114783987) (lf 17114783987))) (node (node (lf 43433863536647) (lf 16107462720) (lf 43433863536647) (lf 43433863536647)) (node (lf 135801968418967) (lf 1144009971320078382) (lf 135801968418967) (lf 135801968418967)) (node (lf 16980353229) (lf 936838887815544859) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 1062950674377408560) (lf 3293443) (lf 3293443))) (node (node (lf 153935386165268) (lf 1144052852273938499) (lf 153935386165268) (lf 153935386165268)) (node (lf 2089151) (lf 918834385984782390) (lf 2089151) (lf 2089151)) (node (lf 7986798663) (lf 1130537662727225452) (lf 7986798663) (lf 7986798663)) (lf 3359035)) (node (node (lf 8486322024707295297670) (lf 1144030862041055260) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551661581) (lf 139646433230920) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 972886380558991372) (lf 1957999) (lf 1957999)) (lf 3506539))) (node (node (node (lf 1006706695) (lf 94564442988588) (lf 1006706695) (lf 1006706695)) (node (lf 12148170899) (lf 131952938582060) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 1130537656284774412) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577798329) (lf 828752495148138532) (lf 16577798329) (lf 16577798329))) (node (node (lf 1171593) (lf 16107724872) (lf 1171593) (lf 1171593)) (node (lf 12416639145) (lf 1080963978207084596) (lf 12416639145) (lf 12416639145)) (node (lf 827427) (lf 138001863180336) (lf 827427) (lf 827427)) (node (lf 3293453) (lf 8560172056890246201400) (lf 3293453) (lf 3293453))) (node (node (lf 303139) (lf 810743593928343580) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 1135039059707527222) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 197919140266084) (lf 1062924286098276360) (lf 197919140266084) (lf 197919140266084)) (lf 3162439)) (node (node (lf 1400875) (lf 1144008874627416108) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 131955623100494) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1144045712696983726) (lf 9002749776382260445198) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3309943))) (node (node (node (lf 13355835527) (lf 98966985769012) (lf 13355835527) (lf 13355835527)) (node (lf 101716973740197) (lf 9371909854331165917228) (lf 101716973740197) (lf 101716973740197)) (node (lf 761931) (lf 81367081902100) (lf 761931) (lf 761931)) (node (lf 2072827) (lf 972885282657959972) (lf 2072827) (lf 2072827))) (node (node (lf 945853788350218387) (lf 16107724878) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 2056383) (lf 1080976072835170356) (lf 2056383) (lf 2056383)) (node (lf 1925283) (lf 1130538758749208632) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 9002902928456405270596) (lf 3195173) (lf 3195173))) (node (node (lf 125905692598437) (lf 1144013269854748700) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821732469624815622) (lf 1144026463994478656) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960235) (lf 972891877848776712) (lf 16040960235) (lf 16040960235)) (lf 3424597)) (node (node (lf 59926672416781) (lf 116559507521600) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750412361) (lf 1135023662652194900) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880275) (lf 828743699055116308) (lf 16577880275) (lf 16577880275)) (lf 3506559)))) (node (node (node (node (lf 1204363) (lf 16106676252) (lf 1204363) (lf 1204363)) (node (lf 26941189316623) (lf 131955758006358) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544308438262509879364) (lf 1130484879457419272) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443416757) (lf 738672805482364950) (lf 16443416757) (lf 16443416757))) (node (node (lf 9887797112474035109892) (lf 13086818368) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 65424633159703) (lf 95662746632238) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321749) (lf 1130511268676403222) (lf 6510321749) (lf 6510321749)) (node (lf 8523849825) (lf 9003056033251550101540) (lf 8523849825) (lf 8523849825))) (node (node (lf 12282159251) (lf 16107724896) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 1144046258828066868) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 1130534362313244752) (lf 15906676933) (lf 15906676933)) (node (lf 3195187) (lf 9076843028238220197958) (lf 3195187) (lf 3195187))) (node (node (lf 100617059377319) (lf 112156629106716) (lf 100617059377319) (lf 100617059377319)) (node (lf 5302231115) (lf 1144052852273938496) (lf 5302231115) (lf 5302231115)) (node (lf 132507057823917) (lf 7305649320498383061004) (lf 132507057823917) (lf 132507057823917)) (lf 3490145))) (node (node (node (lf 4630814725) (lf 138551552704636) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664260750) (lf 1080962878158569516) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9003002018649834406036) (lf 1130484879725854732) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783959) (lf 972886381230080022) (lf 17114783959) (lf 17114783959))) (node (node (lf 1216014783430647818) (lf 138549404860480) (lf 1216014783430647818) (lf 1216014783430647818)) (node (lf 9076653869361651925142) (lf 1080981569990737966) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523620447) (lf 137999849750566) (lf 8523620447) (lf 8523620447)) (node (lf 3449251) (lf 118760409694256) (lf 3449251) (lf 3449251))) (node (node (lf 33537050976269) (lf 11275075612) (lf 33537050976269) (lf 33537050976269)) (node (lf 581699) (lf 100062001217590) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 1130537662861443182) (lf 16577798375) (lf 16577798375)) (lf 3506491)) (node (node (lf 101716168335497) (lf 1144031961552699420) (lf 101716168335497) (lf 101716168335497)) (node (lf 100344827939107644646129676) (lf 1080980472492359756) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503516619794991923246) (lf 6789068429939049660430) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3342701))) (node (node (node (lf 1543626759) (lf 1144008871808360492) (lf 1543626759) (lf 1543626759)) (node (lf 8929043885775664726162) (lf 7896125292435443646508) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116164759) (lf 1130485979371716622) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443449529) (lf 118758262046756) (lf 16443449529) (lf 16443449529))) (node (node (lf 14026907785) (lf 954875284275494988) (lf 14026907785) (lf 14026907785)) (node (lf 499755) (lf 98961281515572) (lf 499755) (lf 499755)) (node (lf 106994141370981130044981282) (lf 138004279394352) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260687) (lf 972891881070002232) (lf 3260687) (lf 3260687))) (node (node (lf 1368227) (lf 963865983540641820) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 5235081280) (lf 117111747289221) (lf 117111747289221)) (node (lf 197919140249672) (lf 7674674271766769500168) (lf 197919140249672) (lf 197919140249672)) (lf 3342663)) (node (node (lf 11745468587) (lf 131953073651758) (lf 11745468587) (lf 11745468587)) (node (lf 44535523139599) (lf 1135024762163740750) (lf 44535523139599) (lf 44535523139599)) (node (lf 132507057856721) (lf 972886380693209102) (lf 132507057856721) (lf 132507057856721)) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 98962489499700) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103916265447573) (lf 1135039059036438572) (lf 103916265447573) (lf 103916265447573)) (node (lf 679963) (lf 1130504671472320532) (lf 679963) (lf 679963)) (node (lf 2072701) (lf 7674737337554715590692) (lf 2072701) (lf 2072701))) (node (node (lf 5704491029) (lf 116554675683395) (lf 5704491029) (lf 5704491029)) (node (lf 1126004373065187498) (lf 98962489589812) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1876069) (lf 1130531062973005892) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 9076734940747651481668) (lf 3326245) (lf 3326245))) (node (node (lf 99517413499013) (lf 100062001020956) (lf 99517413499013) (lf 99517413499013)) (node (lf 117661100425350) (lf 16106766400) (lf 117661100425350) (lf 117661100425350)) (node (lf 16040943787) (lf 1071975467697684488) (lf 16040943787) (lf 16040943787)) (lf 3408215)) (node (node (lf 90673421238059478307651596) (lf 138549740404800) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16174948557) (lf 9372081013107238862932) (lf 16174948557) (lf 16174948557)) (node (lf 68727329415221) (lf 7231952420594004721684) (lf 68727329415221) (lf 68727329415221)) (lf 3342721))))) (node (node (node (node (node (lf 548871) (lf 13086752796) (lf 548871) (lf 548871)) (node (lf 130304812884133) (lf 16107503688) (lf 130304812884133) (lf 130304812884133)) (node (lf 5704933395) (lf 1144046261109768278) (lf 5704933395) (lf 5704933395)) (node (lf 13724936101522781798452) (lf 7674728321559367811092) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 92368171745412) (lf 1144013269854871604) (lf 92368171745412) (lf 92368171745412)) (node (lf 6936804533563976614036) (lf 1080962878292787246) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810643) (lf 138003206012948) (lf 1810643) (lf 1810643)) (node (lf 1139548161054703804) (lf 9002902910864219226148) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 98966046916740) (lf 1144030862041055299) (lf 98966046916740) (lf 98966046916740)) (node (lf 8389140541) (lf 954862083492184116) (lf 8389140541) (lf 8389140541)) (node (lf 7852630117) (lf 1130517868967493702) (lf 7852630117) (lf 7852630117)) (node (lf 3309863) (lf 9076843027138708570180) (lf 3309863) (lf 3309863))) (node (node (lf 8412526040113757855906) (lf 112155286831132) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259987013) (lf 1135023662652096576) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429788191944845590572) (lf 6051171644292049518604) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3359067))) (node (node (node (lf 7158066364012550996100) (lf 139651063988252) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34637770711055) (lf 138554572603516) (lf 34637770711055) (lf 34637770711055)) (node (lf 12544308438262509764628) (lf 1130511267736879112) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2023543) (lf 972867689532129302) (lf 2023543) (lf 2023543))) (node (node (lf 11610988677) (lf 116553870237760) (lf 11610988677) (lf 11610988677)) (node (lf 93696104730989123407757334) (lf 1144009971319963694) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369941) (lf 1130533258909286422) (lf 8389369941) (lf 8389369941)) (node (lf 211114689265728) (lf 972885282792177702) (lf 211114689265728) (lf 211114689265728))) (node (node (lf 963870385950048390) (lf 139646433230915) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341879) (lf 131953609670710) (lf 8523341879) (lf 8523341879)) (node (lf 1892455) (lf 138004682965102) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 9003083079038570184784) (lf 3359031) (lf 3359031))) (node (node (lf 127004935774343) (lf 6443089948) (lf 127004935774343) (lf 127004935774343)) (node (lf 1679437) (lf 139646433083464) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 9076536751577721241612) (lf 139104127590573) (lf 139104127590573)) (lf 3342691))) (node (node (node (lf 10000375941) (lf 94562496806956) (lf 10000375941) (lf 10000375941)) (node (lf 167129056133164) (lf 1080963977670213676) (lf 167129056133164) (lf 167129056133164)) (node (lf 65426780905495) (lf 1130504670935449612) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421687) (lf 6789149506826970382372) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 11745222791) (lf 139651063988288) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558581) (lf 1135039059170656302) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827031) (lf 138003206160422) (lf 1827031) (lf 1827031)) (node (lf 3178761) (lf 1098987168514752560) (lf 3178761) (lf 3178761))) (node (node (lf 10478164998020038606860) (lf 94562295316508) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1663171) (lf 1080980471015964726) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 7674584199774221926408) (lf 16040911015) (lf 16040911015)) (lf 3506497)) (node (node (lf 128104447385737) (lf 139654083887132) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306155323589) (lf 9371909871923351961676) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203907735727) (lf 7231862345302922264590) (lf 140203907735727) (lf 140203907735727)) (lf 3195253))) (node (node (node (lf 4765048839) (lf 95668451147822) (lf 4765048839) (lf 4765048839)) (node (lf 31339638464533) (lf 1144008871808450604) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076770979996205891734) (lf 1130512367651176462) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1108019664322756792) (lf 7305739405685070168100) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1543675923) (lf 1135019269370642508) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558540946620442) (lf 1135006070465888308) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1876131) (lf 1130511270958104632) (lf 1876131) (lf 1876131)) (node (lf 3375389) (lf 8781695115361749106744) (lf 3375389) (lf 3375389))) (node (node (lf 10773132750418740527108) (lf 819754091852234780) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412670172895966150788) (lf 139646433034304) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132506789388457) (lf 972885280778911752) (lf 132506789388457) (lf 132506789388457)) (lf 3359055)) (node (node (lf 8633859947400709554314) (lf 1144013272673927220) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 61028197523471) (lf 138554572243022) (lf 61028197523471) (lf 61028197523471)) (node (lf 132506990739664) (lf 6789140490831622602772) (lf 132506990739664) (lf 132506990739664)) (lf 3506557)))) (node (node (node (node (lf 1204357) (lf 5235040284) (lf 1204357) (lf 1204357)) (node (lf 1062944631225090188) (lf 131955086917708) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309215443) (lf 1144052852273938528) (lf 16309215443) (lf 16309215443)) (node (lf 16443662549) (lf 8781532965983954173972) (lf 16443662549) (lf 16443662549))) (node (node (lf 11476787339) (lf 963870386754863158) (lf 11476787339) (lf 11476787339)) (node (lf 9002857884217955877012) (lf 819750794525327406) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827019) (lf 1130533258775068692) (lf 1827019) (lf 1827019)) (node (lf 8523800687) (lf 8707800041680603316260) (lf 8523800687) (lf 8523800687))) (node (node (lf 954862087049461892) (lf 131955757334595) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4094009373) (lf 1080981570393391156) (lf 4094009373) (lf 4094009373)) (node (lf 7852564517) (lf 1130533262130511942) (lf 7852564517) (lf 7852564517)) (node (lf 3457325) (lf 9002947965552190685254) (lf 3457325) (lf 3457325))) (node (node (lf 1368103) (lf 6442975260) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 1135024762163740736) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057873101) (lf 7674512144379207122956) (lf 132507057873101) (lf 132507057873101)) (lf 3490139))) (node (node (node (lf 2483101701) (lf 98967322124340) (lf 2483101701) (lf 2483101701)) (node (lf 131403384971431) (lf 783720897457799212) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510599237781) (lf 1130531058946473992) (lf 121510599237781) (lf 121510599237781)) (node (lf 69826975031351) (lf 1062931982679670806) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 918828891447050372) (lf 10939531328) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802102669479) (lf 918829987938271278) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369885) (lf 137999715532836) (lf 8389369885) (lf 8389369885)) (node (lf 3195139) (lf 936849882931986480) (lf 3195139) (lf 3195139))) (node (node (lf 3825377289) (lf 139654083887171) (lf 3825377289) (lf 3825377289)) (node (lf 17114325175) (lf 100062001168438) (lf 17114325175) (lf 17114325175)) (node (lf 7047274535) (lf 1130537662458789992) (lf 7047274535) (lf 7047274535)) (node (lf 3522871) (lf 9076870070726705397868) (lf 3522871) (lf 3522871))) (node (node (lf 8486322024707362447522) (lf 963886874261880860) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59928820162629) (lf 117654187327560) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007368016167084) (lf 7305739392490930634764) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3260777))) (node (node (node (lf 13221666949) (lf 954857689941966892) (lf 13221666949) (lf 13221666949)) (node (lf 3691421747) (lf 954857684640202796) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248573974) (lf 1130531059214909452) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577896681) (lf 972868789983297572) (lf 16577896681) (lf 16577896681))) (node (node (lf 9597722761) (lf 117660831105096) (lf 9597722761) (lf 9597722761)) (node (lf 1405158271937331252) (lf 819754093462863924) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 876645) (lf 1130537658029604902) (lf 876645) (lf 876645)) (node (lf 3326217) (lf 1108015258624950320) (lf 3326217) (lf 3326217))) (node (node (lf 1826967) (lf 131952938418204) (lf 1826967) (lf 1826967)) (node (lf 55531042086981) (lf 131953609932854) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266164902) (lf 891787497708060680) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195205)) (node (node (lf 1044928033423917192) (lf 94569275064364) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130305886822541) (lf 1135039061183922252) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080995317913796782) (lf 8560027918612425900046) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3162487))) (node (node (node (lf 13355786375) (lf 1144009973803499566) (lf 13355786375) (lf 13355786375)) (node (lf 93089501971846011145191444) (lf 963864884700430380) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14564376788) (lf 1130538755930636302) (lf 14564376788) (lf 14564376788)) (node (lf 1024123) (lf 8781478931584518651940) (lf 1024123) (lf 1024123))) (node (node (lf 12013707411) (lf 117653516173379) (lf 12013707411) (lf 12013707411)) (node (lf 2056381) (lf 7822338320538517733428) (lf 2056381) (lf 2056381)) (node (lf 1892515) (lf 1130531062167699512) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 972886384317087812) (lf 3490077) (lf 3490077))) (node (node (lf 88255274414894044026257412) (lf 963869282075574300) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 56630687948871) (lf 112156629106752) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925227) (lf 972886380290555912) (lf 1925227) (lf 1925227)) (lf 3244369)) (node (node (lf 24741897609229) (lf 11274879040) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 1080981572540874836) (lf 1712209) (lf 1712209)) (node (lf 7852679219) (lf 972867689397911572) (lf 7852679219) (lf 7852679219)) (lf 3408255)))) (node (node (node (node (lf 1204359) (lf 6442999836) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 116559507619924) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 1130480481410842632) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549813) (lf 8560226080294565445652) (lf 16980549813) (lf 16980549813))) (node (node (lf 42333143932933) (lf 131953609695286) (lf 42333143932933) (lf 42333143932933)) (node (lf 31339772698647) (lf 1080963977804431406) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056395) (lf 1130494776001740822) (lf 2056395) (lf 2056395)) (node (lf 1148555360443547838) (lf 1044953871812460580) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 5838659603) (lf 1144031961552699459) (lf 5838659603) (lf 5838659603)) (node (lf 16980091061) (lf 1135006070466150452) (lf 16980091061) (lf 16980091061)) (node (lf 15638241477) (lf 138003206504528) (lf 15638241477) (lf 15638241477)) (node (lf 3244337) (lf 1071975471858434118) (lf 3244337) (lf 3244337))) (node (node (lf 10847144907794593103878) (lf 6443040796) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874249) (lf 139646433230912) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307900154029) (lf 738667307924226060) (lf 130307900154029) (lf 130307900154029)) (lf 3408225))) (node (node (node (lf 4630618117) (lf 11275624544) (lf 4630618117) (lf 4630618117)) (node (lf 855780147877691534) (lf 7527082324569524437036) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470204565) (lf 1130538755527983112) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880279) (lf 7674728322658879438870) (lf 16577880279) (lf 16577880279))) (node (node (lf 1215997189164187654) (lf 16106676288) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 135801968320663) (lf 954858784957300782) (lf 135801968320663) (lf 135801968320663)) (node (lf 138553297895628) (lf 936838890701586468) (lf 138553297895628) (lf 138553297895628)) (node (lf 3318163) (lf 1071957873766367280) (lf 3318163) (lf 3318163))) (node (node (lf 153935386165256) (lf 1144052856904466556) (lf 153935386165256) (lf 153935386165256)) (node (lf 4362543153) (lf 1080976072969388086) (lf 4362543153) (lf 4362543153)) (node (lf 7986798631) (lf 1108015258624950299) (lf 7986798631) (lf 7986798631)) (lf 3391803)) (node (node (lf 101716168335525) (lf 117654187327516) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344827939109294114947140) (lf 1144052852273938504) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826438324303) (lf 9076861010750892507148) (lf 69826438324303) (lf 69826438324303)) (lf 3195245))) (node (node (node (lf 1543577607) (lf 107213927219244) (lf 1543577607) (lf 1543577607)) (node (lf 16308936883) (lf 1135001672419377196) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415303) (lf 1130538755796418572) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577667257) (lf 882795691481890852) (lf 16577667257) (lf 16577667257))) (node (node (lf 14026924169) (lf 138551552344136) (lf 14026924169) (lf 14026924169)) (node (lf 12416622761) (lf 9297978767246163886132) (lf 12416622761) (lf 12416622761)) (node (lf 843843) (lf 138001997414448) (lf 843843) (lf 843843)) (node (lf 3162383) (lf 9002893914660080746552) (lf 3162383) (lf 3162383))) (node (node (lf 319523) (lf 819750793317302300) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 1144046258962284598) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1621353597059760200) (lf 1098953083654111240) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3211591)) (node (node (lf 3154485291) (lf 810743601713020974) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132620) (lf 1144030862041055310) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192107241) (lf 9076536752677232869390) (lf 132507192107241) (lf 132507192107241)) (lf 3342711))) (node (node (node (lf 11208417415) (lf 107214463828020) (lf 11208417415) (lf 11208417415)) (node (lf 101716973740181) (lf 131952938844204) (lf 101716973740181) (lf 101716973740181)) (node (lf 1007709) (lf 81372115238932) (lf 1007709) (lf 1007709)) (node (lf 2089211) (lf 8560172045895129923620) (lf 2089211) (lf 2089211))) (node (node (lf 1220629) (lf 138551552344142) (lf 1220629) (lf 1220629)) (node (lf 1466539) (lf 9298077846437966217268) (lf 1466539) (lf 1466539)) (node (lf 1990851) (lf 1130512371275055172) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 9076689904751377694788) (lf 3227941) (lf 3227941))) (node (node (lf 99517145063557) (lf 100059853537308) (lf 99517145063557) (lf 99517145063557)) (node (lf 98531217821735768159698950) (lf 116553870327872) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726091) (lf 8560226073697495678984) (lf 15906726091) (lf 15906726091)) (lf 3490133)) (node (node (lf 59926403915789) (lf 117659019165760) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750395977) (lf 1144030862041153620) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880243) (lf 936830091722620948) (lf 16577880243) (lf 16577880243)) (lf 3539327)))) (node (node (node (node (lf 1335435) (lf 138546787147804) (lf 1335435) (lf 1335435)) (node (lf 61026184060967) (lf 1144031964371599446) (lf 61026184060967) (lf 61026184060967)) (node (lf 12544200348022960848916) (lf 1130485978969063432) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104664461493) (lf 6789140491931134230550) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9887797121270128132100) (lf 112155286855744) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93694038668630720082395158) (lf 954858784151830574) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510321741) (lf 1130512368188047382) (lf 6510321741) (lf 6510321741)) (node (lf 8523849793) (lf 9076843009546522525732) (lf 8523849793) (lf 8523849793))) (node (node (lf 14429642899) (lf 138549404860512) (lf 14429642899) (lf 14429642899)) (node (lf 4362592311) (lf 9372080995515052818484) (lf 4362592311) (lf 4362592311)) (node (lf 15906676901) (lf 1130537660848177232) (lf 15906676901) (lf 15906676901)) (node (lf 3375413) (lf 9076861042636729712710) (lf 3375413) (lf 3375413))) (node (node (lf 96218610196615) (lf 131955086163996) (lf 96218610196615) (lf 96218610196615)) (node (lf 15772262603) (lf 112156629106760) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091597) (lf 7674584201973245181964) (lf 139104396091597) (lf 139104396091597)) (lf 3514795))) (node (node (node (lf 9463472261) (lf 139649252352126) (lf 9463472261) (lf 9463472261)) (node (lf 1071961176664227982) (lf 9297969755648862617644) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9002984002601856041108) (lf 1130485979237498892) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783927) (lf 8560181045397803286550) (lf 17114783927) (lf 17114783927))) (node (node (lf 1216014783430647814) (lf 138546787147840) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 9076626847213796245654) (lf 9298122879135705120814) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376054863) (lf 1130504672680280102) (lf 6376054863) (lf 6376054863)) (node (lf 3482023) (lf 1044942872669356080) (lf 3482023) (lf 3482023))) (node (node (lf 51129237020685) (lf 16107503644) (lf 51129237020685) (lf 51129237020685)) (node (lf 614467) (lf 131953609785398) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 1130538762373087342) (lf 15638257863) (lf 15638257863)) (lf 3350935)) (node (node (lf 128105521160359) (lf 16106913820) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912724082885) (lf 9371900864724097204300) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203907735787) (lf 6051207674188580175886) (lf 140203907735787) (lf 140203907735787)) (lf 3162479))) (node (node (node (lf 2617368583) (lf 819750794189783086) (lf 2617368583) (lf 2617368583)) (node (lf 1482805) (lf 918828888426643500) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 1130494775464869902) (lf 135804116066455) (lf 135804116066455)) (node (lf 15638143161) (lf 1044925280483147812) (lf 15638143161) (lf 15638143161))) (node (node (lf 1712269) (lf 112161125564492) (lf 1712269) (lf 1712269)) (node (lf 516147) (lf 954862082686713908) (lf 516147) (lf 516147)) (node (lf 1892581) (lf 138004547862576) (lf 1892581) (lf 1892581)) (node (lf 3375385) (lf 9002947957855609290808) (lf 3375385) (lf 3375385))) (node (node (lf 1400995) (lf 95663954444316) (lf 1400995) (lf 1400995)) (node (lf 1026937276964839618) (lf 116553870278720) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16175145191) (lf 972878683709046792) (lf 16175145191) (lf 16175145191)) (lf 3457353)) (node (node (lf 11611234443) (lf 1144009974139043886) (lf 11611234443) (lf 11611234443)) (node (lf 61028331806791) (lf 1144031961552699470) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507124990184) (lf 9076861011850404134926) (lf 132507124990184) (lf 132507124990184)) (lf 3391869))) (node (node (node (lf 1122313) (lf 107214464090164) (lf 1122313) (lf 1122313)) (node (lf 101716973625493) (lf 1144046258291195948) (lf 101716973625493) (lf 101716973625493)) (node (lf 1007691) (lf 1130511268542185492) (lf 1007691) (lf 1007691)) (node (lf 8389566573) (lf 972886382169604132) (lf 8389566573) (lf 8389566573))) (node (node (lf 5704687637) (lf 116561319559252) (lf 5704687637) (lf 5704687637)) (node (lf 1548349) (lf 131953475567668) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 1130533261996294212) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 1044953873959944260) (lf 3162407) (lf 3162407))) (node (node (lf 125906229502117) (lf 131953609588764) (lf 125906229502117) (lf 125906229502117)) (node (lf 126457193447558) (lf 138546787237952) (lf 126457193447558) (lf 126457193447558)) (node (lf 9224444023324234301610) (lf 1098997065461956616) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424599)) (node (node (lf 90673421238057828838834188) (lf 139649252048960) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16107839692) (lf 131955757416534) (lf 16107839692) (lf 16107839692)) (node (lf 64329148440629) (lf 7305739396888977145876) (lf 64329148440629) (lf 64329148440629)) (lf 11275624476))))))
set_option maxRecDepth 524288 in
private def p26679 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcf414e900d0c0e1356813875a89a3012c1e78362879b0f341e18498836b3a340da84d5099a413474a84d11c9a40cc02c829903321bfc3ed86c70f8e0202268d0330a82134482445078a1a3a4a268ce8b00b615040ae904d1d2a141c74784d1099a18ac04086cf1ef21b32826c6531d15412e31a84fa8a0f141c74986591d1541267be8e7ca08f1cfc3eb47a38fba1e8c26e47d58f261f523a9c15d03651ade35b8752a08b1f6c3e75043803a02ba0dace8d1f0a06d2820c15700b23f6e29b8fdaa07f0abc0d9503d867600c41ab41b59d1a39f40da8e4d20723a2a81dc5750b9d40e602d862b0ca6197c0408e951cd21b3414c87930e0e181a7e0c5d70a76173a0dac1b51d1a3f04819ce69205b197c7454fc19d1615040ae8e7d00b618ac329865901023a5474986cf0d9a14d42f58f798e7e1e4c3eb87191ef218c414990329ef31a343478e910bae3de27d4c3431f811f1e3158e8a836b3a347c28e8f1d1a39f40da8e8a8c0f055c29c81988adf15047d441b580b618ac04086cd0f261c64367873f0eba1b243ee87c7067a15bc7268541036a3a548068e251f5239a432c8e930bd619fc30286070826097c1358ded01da396c0868337008e40b41255035882610cc1ab8e72836b15bc726805b0c56020436687930e3240d471281b5055e04b473450378fc21e5c26541b58a8205740d981b5037e085c72d8cb91cd140d62a0815d1f520adc7349033836a085c72d8cb9866e09222b7c05b0c560204329856e8c5700a4018802d206515be74a853902ae0cf465c86c90d9e1b343ee873f0f261e8c3ae870706ea06640cb862b042e13742b785711d2214ec2ea833509921a5a819cded1ce610cc1a1851706c940c610e8196a05f1d6c8138196a05b07d46cf502b808e3ed2808d0110e1140a67b08756a04f1e4c383501f8eb6407c2a9502589fe1562811c5430c9a408627885d4a03f1e4c3d8501d8ab23f5c80dcfbd0f513f4610f819688d33f44124446788ce1234234501980f63dd280bc40908c9405629084311f853ce61a18f38a0270a747ff50118e7e1ecc2aa500f805e00ac6cf500d8a6a111c1ba500b8f261b32804c06b010d0b062a4806f07010afe15f82f105813ee60aa8fb89fff055c7ff5007842e1742802cfcd0ab5400e0ab821d032e02dc800c7030db71f4436d4fff8a5e018c0cc437b868a0dea7fec07506fd0a460bb8105051b0a44175828c9ebf01ec7af4a2b9ffa1a8c3508a2a9ffb288c7fdc69f14493fe62458485065e1a5a7fbc63f1f453fd60ad804903093fce07681068e1f1f0c3874ff18a5a15627f7c52503190ac615b82b103993fb619582b89fd71cfc3d94fe981da04327f3c15d1fcb152c0da4fe385461fc4395c7d90e553f8620585f89fbf1f743e34fdd82be077c0134fc780b63f1a7edc29903313f6629c8fd7867a0dca305c33d00ce0dd20b7c50f02de182c7eac6f90f821f227e9c15d0a8e13ea7e8c7ad1f9f1f4438b4fcd8ba61ea27e5c7db0e253f267de876a9f8f0cf41b980810eaa1f6c3634fc5872e0e2c61447758fb21dd27e1c343008a0d922fac4fb0cf217d424c4fc1809e0d927dfc33b06a93ef63ed875482d705540b545f38cf217ca7ddc33b0a060e441aa45f38be612627dcc2670a0a00e40b64fb78c421a227dac0ed02111a6626483350d31192e33b84c50c961a5a7d9cb93181a1a7c605468b896a1a2a088c6750d121a2c2f8851b09f5042e085800f02210026004800307620272358c04f06c11abe00586b10d5d3ec62bd83a49f5b01e47d64faf8cee18d434b848d0bf11b8e3ec86e29f5b0d1422f854907051a6e199869a9f5714640dd856c9f53057415681bf03653e9e282816a9f4b0d147c14fa3865e1a527c0c5290ab5001e00380011f013e8612d82fc9f3f12c41eb4f9d868a14fc1c04f9b84a60aea7ccc7db0f513e5e07681268d3719dc34d4f958f821cca7c3c3451f0d3e4e1a1815b00a2009a7c8c40909311f2e0ee820a8f7f1f6c3df46b78d6e1f2a7c7cc6d09313e3637a87aa9f17149402883629f131e4c3a946f58fba1bd27c3c45906f93e1629f8f7c9f0711641c046fd81da0134142810c8d771aec37e4f818a0615647ab83569eff0d141be4f7d868a0dfa7bac3451ee93cde28f85b08ed33cdc3b44f7b8cee1a627bcc5750b993dde33b81b50a8e152c34d4f758a9a0dfa7b9c54b03653dc60ae81b49edf077411e443b896210ea7b6c34507053dae1a2854d07053da60ae854d03691b4e3e886d28ecf1fb43b347b98fa21ee27b3c7d10ff53d9618b8f638cea1a2a7b0c7dd0e9d3d7e2a681b28ef71fb43bd4f5d8dd21e5a35fc6bf0ed11c363f0870c8f071e7c3c146bd8d7a1dfa7adc7830f3e1cb27acc7230fb21baa34ac6770d293d5e3a787dd0f552a6e191832915353d562ba85ae8fc71c8c3ec87e29ea7150c2e64f5189d613c42e647e78d821f9a7a7c2db05453d360af816105f93d2e0ee82109e770c7c79d4f498e861ba63f086e89e8f05c418a820a8e431f843904f45868e0d2424c4f438806112a7a0c2531e7f077418a82fc9e7b04ec25781448d8b1b143bd844a9e77093c1514f398a420d923a4c6f30ba71f6c37f45d18ba213a42e946c38d861d2279bc7c30fe51c463f687109e6b102421e47df8fc21f7a3f5c7ed0fd51b0636086ee9e6704ec25183050289) (q (ReplayFast.packedGroup 6 0x396c6f68fc31cd209f403681b51cfa14b419e8ff10f561ea43d787dd0fb61f043a787550e660dd42228373066e105c712811b059e106473986d7886611ba20cc25f04fa042c82f9034882f03b48304373836a39f4296833d1bda3f0c7348ff10f521f6c3aa8375088a1ebc3e0873304fa010403685511d2a403471280ed024e0a4c3318337086a0b3c12f810c86ab39340da8e7d0a5a0d540d9875b0f261ec474581b506ae154a0d9c27d20f23a540de806d02ba39f419e900d1c4a0ab40d981ad0a8e40bc748435584fa39f40da8e6902563894745835706aa0e0c10b8ff102961ea46e587db01b61b5c8358d9e86af09f40da85010a063a4c80a8e7286ab396c74a8e691d1606d473e852d067a09f42a88cb7196a198c19b90150ab639cc3d587a90f5a1ebc281803b0fba1f6c3e887c10e9e1d543fd873306ae0d541ba83730832105c07f839d097e0b3c241862f0f1240dc354507980da06f47a450778e7e1c22838c157067a1bfc3aa819906ea0a4c2228126a0c30adc093505d84fa417412343d787420f5a7e1c27d036a13f42818fc2a07f0114804502f842e03246e5905907ce1d6436d80be8d37131434d4fe58c4e198a3bfc03b067a1eac3d487dd0fb61d3c3aa835506ae0dd41b98419082e12fc1ce84830efe112a7e6cfcd0ab13dce0ae82b71ee53f4606a827c855f0574157854b035d3d260ae903e8ee71f843b945f39e920ce2208c5f3093203cc208427d84fa396a7afc33b06ad351e0ab81988fab055c29787d48f9f055c82c8229205d0e0e03b815d056e3f921c0c15d1ebd09f66a381b51d1641e413e83450706195c32e90711d2a3a4c29585010bd615543d487db0dfe1f3c83b8fd10702111422c86331c4a0a4c14e90471c993f462a685451c9a3a444ebc1571fa10e0e13e8e8b1a8e39a41c1845920c10e0e734827d068a3a2c83c8d47025a04bc7128ded00f203b4093832d0296372c02a83831b9639a429385490a9a151415d8e4d047e094c10e89d7059a413283bc1b500f601d4726900f1b9541c602c907102ba393283ac4830eff1dfc3ec878aa0e3016402b8e4d1c4a3d7e1568f5ea01f14bc81846cd8a0614a42ab427d9d16351c0da8e7d071e403c32e8e9320f61ec43c986cd20ea016c19e86571d2a06d41c7865d1d2641ec3d487db0eaa4034712852d06ea11143d887930d9a1bfc076827d20e239cc027810d05a641dc0938e4d00e240c46e5500f9a8e39a40978e8b1a8e39f4734812d1c4a016c0da838f0a5a37b413e902b201e0204367873f0f66156a13ec05b036a0e3c219827d1ce641c47f8507b8a023fc281fc54b207d41e66a381b50aa2073c0e986570cba0b5474a8e930a5614042aa87a90f621f6c3c987550d9a41dc80c8e7ca0ef06d4295833d071e016c1ba900d088a389403b812701da41d683a8dec9f070d142a68f82a0eb016c0da838f20e700b40405071806241263d890338f261b34040502d80f63daa7f5c6cf1fd6155a746cfeb0d9d06d60da902d1d191f5e38484dd0e7e1e9a3e3c0790f8d10ae215849886ff12c421e41b5836a3a3429f83450fae01bc1bf47d79cd206d46a387d700f24182221c0590a6e110a3ebc1b51f0a3a321b6c34500f60dfa0dace8d20663a2c1b681b51a8e01b4726806b1c4a0a5c73e853900a63a3432986591d2a3a4c22385eb0c661f4c3e0870520ad06d673e81b51d1a0e247458e730cbe419c8388e688e631f743db436d9d1a40b41b68e8a8dbb01140e0808686db39a473e90731a8e396c74686591d26194c74a86dd1c9a15041b646dd866e17ac29a806705323f6c38486ff0e7e1f6c3eb87310c660b3c223825f04d638946f680411fe50db674686531d2a196474985eb02ba07040d881b320d20a4c6f6826b06da1b7473987c9808a021a36ec50d083618221b6ce8d0cb23a4c0da82170ca63a542f585350f921f143e087db0dba1f3c82486331d220dac1b68235017e372a839ce69036a3a341c48e7320ce41c60978deca0df1f6c36b506d83ea14241da8f78a0d7022405b4fcb9f96091a826c157209941a60208086a0cf145c39a47cd8e12182439f87cca0bb07d482e50659fb6418e37f87db1f531c4c65c473588663ea2283c7ed0e6a0b9a0dace8d036a141c816807900de351c7349061825a389282fc03720bb036c6cf4fc384fa3f0c73945079d1a141c0da503182ae40c281cc11b06e9141e745865f1cfa014c283806b00da3a2c7268e250ca618ac74a45079cfa351c745850700ee40e472645079cd20cf40298e250ca6196474a8e930a6a111c14d900d0bd6141a82dc5130aea175c2d8503584fa40d282cc53107ce3f5a82bc2970c0d06d67468f850369411e0ae8f5e8d6f400405d44439fb617ac31990470e1106d60da8d471d1a40b435b443f887e121c22146b79cfa39a4745833d0ca6196474a8e930a6a17ac35b80870ad607047268e5b00ce0a647ed87090dfe1cfc3ed87d70e2641243188e910d1a174482ac21719711ade0148045008239cc6f6850d04d6106c1ab86b70c11414e1a18364a0a31b6c3ac504f8926123c230504d832e09247e5cfcb0dfd1f5614b819889a30d0c26845078eb61f54319427d886610d42838e7284ef09f413b82fca093194c32c8e951d261a3c2f586309fb7055c7ed5027843e277a7bcc5710b111f1e29f8fa48c57) (ReplayFast.packedGroup 6 0x2e9226ac71d09aa181a04ec06b201207047bf82c51cfa0e1404e83f507c20dac6e3901520ce37541468db904d62c3204ec06b1efe40240e080db1cfa0e141be833d013a2bfc8338e491d16371a747c26b15b93a2e29c821d066e413257fc2c50ad619641468aff059a2df204ece5720ce395c28b8653013939f66e48e4b1cb2017c10e865320ca3a226e9c0a1056201ac7bf808701b607046e94e638e0a396e7ca82cf866e0b3a6e9c0a11cfe0df46e68e5d1b42393c6e5c3e1196f087404485390fb532d605b900103252b3e6e48d9d0112392c72c821d00be32d405d80ed0db6049c381829303250ac60358087058a32dc0e68e5b00d632dc7bf8acf058a372c6e982b11cc60f846e18db90ca239a61468e7d1ba9374e0358f7f159e32dc6e580db058a374c1f08dcf1b0e36e429680330ab61eac7b08e731cd2371a739c3b11f75372e06d82c51bd639646ce8dcb006639cc328828d1d0e39f6135833715b139ce74082c51d1214ac2ad87ab1ec23eec7388e69a02a198a65bcacf00d63dfc65b8e7f07c2373265bcf7f196e39fa731cb2d05962d72567c06b1efe0b140e68e63159e0fd4734838b07c2373a734c7d9058a3a046f583911ce240541468e8704d6198c15b8ae305962b4a731c7d91cb7105c23784350cc539361c583851ced2b3e162806b1efe07343ec8e4d07160e146f88e77202a0a3474e826b159e0b143314e4d80d63dfc3ec82c51d0237ac1c88e71202a0a34743826b0cc62b3e15b8acf05962b72712c37d1b9a39747278ded8a7208743e9c7d30e39374e1d98dcf1d3e368c030853501123f5c3ac86db01710ece296855b0f521eb47de876f1fae0fe403083a71b0e0ec41d98dc71b3e37426e5c3a707620ecc7388e831b3f14741b14cb79d2e14b42ad87a91f7a3f5c0308dcc813b37946e18e451b2e398c72b803302ae02247ed83630e020e9c36886af01f2027265ace591b92392c6f58d9d02ae087402f8033011202ec36c86db0e06064c0cb829309ae049c07286ae8ff707347b587d88fdb0df46f28db91bc61f863db8539043a1f4a3eec3e107be374a3edc0bb2002065a3ecce7f07163a5a3e9c75d20ee065a3e8c54703611f3e73f83851ce91f0e6f8838b1bd510467a2841082df017c801415582aa05ba3e0c52f0ab51ed629887ce8f4f05747bb427d868609f220bc077082d1e9602a900e88870a64221479f80b240c2315c0670c551e7619e900c8f27019c82b479182aa3e9a3c6c6751f6d051609d81448d0319bc340416982aa05a20b3c15502cd05b60aa816c828f04ec0a34149827605220a0c13b0281050e09d814286a30cec1a8435386760d4a1acc33b06b11d2e1638f3a8337055c0cd419382ae064a1bac33d06e9065e0ab8196832b055c0ca46918ce21a421b8c33d06e10dde19e83768e5f1d2c39746f18e961bc2372c74b0dc91dde3cf879c8e7f1e7c3bb46b98e7e1ae2367c73f0d9d1ad63c986b48eb71e4c3ad46d58f261b523b2c7c30ec91d7e3e1875e8e471f6439147398fc21ce2359c7e10d651d8e3f087628e771fb439d47278fda1c9a3c5c7c10fa51dbe3e8876e8da31f7436842518fb60942356c7db0d5915ce3da857289bb1e9c26e47898f4a1372241c79109051e1e3c584828e7b1e34241473b8f0e120a39cc78909050b9e39e82e68e6f1ce4173471b8e760b9a359c73705cd094638d825080171acc00546ad8d5a002a35ac6b500151ae635c800a8f6f14e403383e11fad1ece2a2837a8f1f018482c460780ce181a160c34505811d561a28ffc8e9f056c7f747338cf23f8238ec0671fb11c5e1a38fb08d1719d434546b186861ac2384c0791f0d1bfe03c8fa48ddf15047d545f98cf217e20f3c15f03cd1a4e33b86928d2f19dc34b41b182ba06c20d7c15d035d0e961a383a4831b056c0c6418b82b6062a0c3c15b030d06260ad8188835b05740d6436186860d821b3c34306cd15fe33d857e8d1319d434446878cea1a1a342c6750d0909760b0825c830b056c0c2436386860d8a1afc34306bd1a6603b8f728adf01dc2b7464b865e192a2c5c6770d31154e03d8f6887030d0c7c5437d80c2019c6e0427d87920d8a0dac2f705e60aea050c1b51cfa02840308380836b0d1413e81b500d60df422c8e8a87033f446e54357837a0e0210ac5f10c99066629781571f9a06620dac27d1c4a06d403680d51b9601747ba80a0841f083c1768214836b389472681b51d150d5624182e706aa1e3a0dac27d00c602840da852f08d23a5414e8fff0e121cfc3d983570aaa06d226dc06f1ef913462a28f7c88d30d1422b82c0883315d42d643658a5a41c47cc8ff08143028472d42218a3a1342050c27d036a39f4050852d01b603546cf8dcb0112400a10dc1570a5a0cf47f887a90fb61bfc3aa9039033106ce1958f40814306d473e852d04fa393403681b3070e3a2c7398357008a405404381bd1cd2396c0508ded0256389473481b50aa2198c19b83830aaa085c23440a184fa01141a18357036a32dc65a80f708660d941b0851d074e3a3c2aa87ab0f5a1f743e880db01aa1edc368871d0e2e367c6e5905d011207d4110821b0142092c04f858b0b1212bc18282cd0596001400184db028a09441b9c6ef05ce0d563cf873c836739341aa8ded06e63a2c0d9875b0f261ec40da8e7d0a5a3f0c2a943739d16))) (q (ReplayFast.packedGroup 6 0x37321f1c00b01420d4c1f180db14020f847408e4b1cb23674297808902dd0f8e1a9800b001202841f183e10e2e3a021f1c3e300ba073404280db0d6e1ae41b887591f7a1dbc3d487b71ca23654296855d1c920fe42ab83a719651ae62238e250f6e195c72946b79d02392c72c8d9d0a5e1ada1f1ce2307c22b3a074c6b91ccd02de0958dee8017028400580b71b8201b47b580e90dba374205bc009001636fc1f180a1016e197c00580a107c600246df80b7056203a48338db9058304ac6e240b79ba2373c3ee82c10a5e40546eb8dd5053a14048088ffe80170f8c00480a1001601b47b580b70382021c83480450e3a197c3a886b9070a04ac6f446b9825637aa05bc00b00da3dac1f1800901421ae405b8045010e06f40508dd30d7204ac36b87c280170f8c3ec865f001500ce17482c2801702841f183530fb2002406d8cb719720e140058e471c92419c0958de2801702841f183530fb2002406d8cb719720f8400587fb0ea1002e05083e1067a419c6cd815700ba08743fd8d991bce02240738033001602ea6cdce550256379265cc65f15ff392c02e8e67052e2bfa65bce231c3638746c983e100c232da35bc0890d6d1fee00487fb00ba0a5c57f87930e061b6c06d8e8b00ba365c04480b895ff32e472c47fb9c46387c70d8e1d00c23a2a3ecc3530142366c6d080a107c61ae480a87fb001202dc02e80db0fb22bfc044821d0d6e065c1f085d31d021ea47224da18a5e14e47404d9b9c960e2c72847fb9d3a0e2c74347d99b460e2c6ce46b7843a1f6a1f1c0a107c61adc6e643e387c601140368f6b010e07043ec46b78142002435b83530fb2389c02e80db1cba368404486551cfe0f847278e9b0a72087422380bb20a20dda35bc0a100121fec7138e6b00ba397406d8da10112366c1f08e4f043a1adc3c94d9b80ba392c14b8cb9843a418c0c94cb59f9e32e23fdc3e3008a01bc7ce87fb010d24ee030893b1c3532ce27e8362996338a42968fd720360df2567ce1b00be388c49dcded1c391f3e14b84d48ea3399c1c28e648e3b388c1c28e2080171b6c005455d806e14b4739902906e914d624983d287c71f3c0378f9d1cea0e4474b43dd8f520df62ae84cd0ab50d5621b8f3886a701bc7bf42b180de3e7205fc4c902a502f61d08090816f38a41c58e22813b1ad43834009814201ac04e800f0052011401f8041001202dc09382931ee602f405f8d871b8e36e46e183b105620df46e085391276351c07e87011ec20d4a158cdb90ade37146e686591cd102fe1f080610f6e04f434c85410362085c05f86d90db63d843ac8fd7099a14d473d8da707623efa09ec06107c236547248f69011202e407cc6d90db63d843ac80eb9f7e13347eb40bd9ee60274007806b024e02dc0048f9d007e011401480a11b92367473880890762396407585410362085c07c83530e9a1d4483786d3017a027c1f281f51d0a3a0c28985d70ad903e6209846f1cfd03ae14980eb1b9102de03580091f3a0274020803f008a00a400780a10f9e049c14980e9027a197c32c828d016e0fd41f08deb1cce3964743833704d62b8a05bc28d014203a405b85410362085c158833d070a01847328d9b1bd2395c73c80bf01120cdc13586d910e625a407c86ae85630a346f58e671cb23a1c19b8e8e816f02dc074413f8cb2110209ec0e900d6070405b83e101d736747258e590112017c10e8cb481d337241c28dc6816f2b3c1c28e571c9214e41584009813a00fc0228029001e01ac0508f730e3a3cec09382931eee002434c80b71b9e37246c38dc70a5a393473940b787c23a046ce8e711d1239cc2958f610f56156a004c041007e011401480a10012373c6e48d871b8e3704739874d0ba6181a004c3e107ba0f8c7408cb1196636747388deb1c96022419d8e7302ae017c3a687510d5a41bc36980eb01d2002405b813f027a089411383549eef3dcc04e80a1008a1c7450047b780c21edc3ac86db017202fc044821d1b2d1c76035871c9ee7021404e4f699b2a0ec47244f3b80d63dfa726cf571d211c767bf86b99c9a3a041c88e70813b01ac050809d1efe1ae404381c1039239547238dc51cce14e402f821d07c21c7235cc06b010e01ac7bf809d01423cec06d86b9037a37147368e6707c20eca35cc1cd0d723da41f0837d1b9e37046e68f73175e0b5432b8b2f1bae18bc0a6814f0d2e2ed27b9c52d08de195c32e84130ab6375c6ea87ab0f5205340a785010bd63f7c7de8697033218141ba862f0d462d9a7b4ce811b921c5e7258e590a5e401474a408d811a0f0c38b4f3b80d63dfc04e80a10fb237446e98aff037a036c79d83e11d02392c74a852f0ba619743d48e871c8b14042aa471d832e1c0c36d80bb0112036c6cc46b9959e1c7472286b909aa1fb41498f968e3b1c741d98dce8e3b0df46f683b31ca11ae61be833d1b8639146cb81570e3a135404480330eba0a4c35c80e5024d3d061d383f89e77374457f8acf07160df47288cb71b453a7e2968fd69d2b017c8074e938a5e065a748c5030aad39f62a28f6c9ba739b41c58e669ba3373c1c58dc895ff39641c58e5e8fbb373c1c88dc687f714b47eb8fc907f50ac602f821d032e400405f409d80d602847bf82b11ba640240e080db013a39f457f83e10fba370c19b8d871b862d8c2eb820f1ba207d45244aff8ad6) (q (ReplayFast.packedGroup 6 0x1f1c8338f1f07123c223eec12d1c851f6603c8f848fa7143c0b647c9873e15fa3c3c14b1c851dfe03a8f848eaf145c784474d87be3f1a389c65f1e551be603b81b2859f01046c2812d02523bac13f8e18840b15340d840dd84f60812020c0db059e010477581bd1d563b3c06e8e4300c60724796852f03863a846db803503e21e4437985d32062377c0348197043e3cbc37a87ab0df2134478f83db01ae3c921edc38b0aad0b3e3898db707b6021c6db8ecf008a010c7848ea1041e07c416743db9d9e014c037806d00d23c7c7558dcb1bbd03766db80dd207e3c24767900900863a8410781f10e260b3e1f783b107aa273206ec0411dd63cac76781c3039206f47508f2d1d5614140f8852f0aba1bcc37b86f50ba63f3c3d58e951bbe035c7928557048e0e2c10f8f1f1e5e033e22c87b28083033c75580dd1e5a010429c83da80830b3c020455d806a07c40b542cf9e5613f41678ea10a1e14442ae42cf81ba3cb476780cf1d56010c0e3877f0316390c12f82971cc60662020c0dd1e5a3b3c0678eab0082390c14b81990e021c1437a8f950e9a3a8402181c70a32062c12f82ce8e9b03747968f2b0eae3c2480a90671e623864135874c8eaf3cac01e878702da386412f82691e6210d4085404181ba3cb476780cf1d563cac3e38f1f00ce03546ef90310e021bd43ab8f090efe3a843c3803d1c3205b402080ed04be09a408684351e611e1e01d826702d91dfe02181c720111d5e06e8f2d1e564054833903f1e6238640e3826b1d421d3601c816c8333018c14b8d4681bb3b3c0678eab1e5614bc06e8f1f00de1be42aa87a90ba606640318e430e3711641a946f99e56140c280855d9e12405479841998a5e065c10f855c81bb037479581991e1240547988501019e3aac2978ecf0eae15620ccc0cf1d56019c2978d371a72140c1c38ff103320a5c721877f00d60d940768e1887c71dd43c340cf8e9a06e475080cf1e5609a479890151e121be479680e11e4a0e441be87ab1ec20f8c38d40cf8df23cb43a681b91d42141403687c9019e38623e4c74d03723a8437c8f2d0a0a01b47dc86f50f561f242aa852d0dad1f2629385548e9b1f4c03690691c321d3413582671e623a8402187af8a46062a3a6c06d0df23cb4043804500863c243a68ea08df301b47958ecf1a7607043d7854120d21f2475086590ea638647848511007a3cc4149826d02da396c37c47d39e561f743e986591e591f4e79587dd202a3c2412f806d0e9a1f4c750474d8a0601b43ec874c8fbb097c03682c51e621f54750828d0a1e033e3a6806d1d4241a40e08f2d019e03761c58712819f14b47f887ab0f521bd47de816d000200d47eb8db7019e03746ef83e11e491f6601e838702da3e347f847d580da1f4e02181b9010d1f46129832b05791f3e26f8f7c8f870c547a547b78086021a3abc7a90ba63a543ab47af838e010c03681b28edb14640c4476b8ede3d041c0475781aa377a3a6cf751e3d1c763d8837c87f70f841fd471b81b636da389c0e11e491b76209810c8db7017c10e852f2099081610281848db30f2479246d79efa3c7a0d9c5410a321d4c0d8818b0366062235cc52503151ab617982108b7b14940c4455d89a23cba1edcf1f00de3e121eac3d509120f6a286c53900ce087c1ef87d2885f08d4215c5471ee10f7611a87d0876739341f14371865a0af21acc42f08550b0630684fa81d700dc1d880ea827b1c3c38d40eb87f21db43b58f611f7a03aa08bc6330f161eba07cc1e509f503a67ab837c8177088c2de40b98a5a140c80e40b78872043204cc3af1f75017603187d48017017c3f0400981420024005813d00da3dac02e8dbf1b92019404c80870052011401f80411b8e361c6dc83b10172373c05b812b0cb237146ea90790a1a106c6eb835920521e7205cc0650aba111c6eb8f49058102660e081bd1b9e37141be87ab1ec2373406d8d8707c6371c09586d71b71017609e806d1ed6002c00480a100ba07042a08087036200a4022803f0082085c04c80b907c203a432f8e7e8173002c09e805d0382280205bce75016e41e432d843f1bde3a6c74c844708362ea205bc0b71cd502667118e211b260f840308089076203e405d405d827a01b47b5800b001202841ee8099010e00a4022803f00821ae402e8e811ce236746f5833b07c60224073874d106a1ab204cc0a10012002c09e83dd00ba01b47b581bd0dba0f8438e808501b61d5c3db812b07c201741d98da31be202641b887590ede0fe41d8846f086639da04cc05d01120f8419e811701721b6483786db0e261dac3ac833707f23f5c12584d901321aba3dbc3b31cd91d5e1d98e968ea3040c07a471d9cbe397429680db1fae365c3ab8fbd1ec21ea41f18e57202a398438bc5010ab11b7674080e91cfe036c6ce837d0f563d8423784331ce20f8e01b8e7287bb01b47b58e2300c20f84658413d801600241ee813d056237246e08dbf0c56375c3298dcc827b0f740058009014204f41f186b987c2280235bc50d1ebd0f8e00483dd0562388c65c8e7e827b07241f183e112761adc72380db1b2a04ac3f68e2520ce392401b813c8d6f01846f687cf1ca90f8e0e482b115fe388a1eec00b00120f8c6df8dc11b9e018c29786b71406046c6a385d307b91ade1f18dc1039a00246df800b06a637243158dd70cae) (ReplayFast.packedGroup 6 0x1c4721800d0a320b3c0c540dd80e60f72067c355008236146ef8055044e3c2401880810d8e174c06e8eab09b21b441aa80411b0a377c02a82271e1200c404086c90dea3d8406780dd1d5613342978f5f1e5a104c13a87131d411b4606e8eab0d621b441aa80411b0a377c02a82271e1200c404086c70ba6037426c8eaa8d633bac02087dd1b090d561aa86c720de01046c282271e120e4c79280dd1d56377c02a80df1d9e36dc10e906a86ab089c78480411b0a3cac1ca8f2d0062377c02a87c70cbe3baa113c0cf01ba3aac0208d851bbe015469b8d3906aa36dc795906708663cb436b8ea1005e089c04083970db21ac2113c505005e14bc02a86c90d8e1bd42e9879102da1e947498d47049e0c2411282270a0e1c2c0fe46d7819e013c1dfcf2b0866149482943559e560efc79680cf009e0d54798850101ba3aac29780411b0a377c21990530a4a3a8438c87010dad1c660208d8500561bd4389c16d04be042a36bc79f1d9d0efe3f680cf8082361470c80cf077d1b4629c852f1e3e1f6479644d9a0623b3a067ce190e263cb40678ece879314941e440cf81ba3aac0208d85005a377c02a80bb1d2a1c1c805808102520e3c7218f2b019e3c7a229c5db1e4909d6026883481bb09d4796893b008236143ee80411b0a3b3c06e8ea1005e09d47968ddf00aa1f1c36486f50fa63cc40978f2b1c32419c21a8f09205614442ae8db681bb09d479680dd0ddd043e023810e877f04bc775436d80ee0ab43a9427581ba09d450380bb0a8e01041df8d8485670134291828503150aa63be844884eb09d41548f1e8557012c1b04275808236146ef8f2b04ea3c24159802f1d4206dc1558eea85670acc27e85050a023a842298f30856701046c2838f0a5a377c02a83c484eb14b40208d85071e377c02a80e78062020480587b11d2103760208d851bbe015406e80e704ea0aa478f84e11d4206dc7758f2b055701046c2805509c23a84028852520a601046c2843304650aa605d854706d909ee292805106cd09d60208d851e120e54124c03104f5039e2b58f2c81bb377c76780dd01ce3cb2100c04901c5039e49d80411b0a015419b82010082361405d85471a7606c410b82490e32402c3e38029005e280a06ec0411b0a02ec2a3805501ba09d407386d71d41039e0208d8501ce0134119c12f1c31039e05d8547036208cc3a982c50082361407382eb057a04bc70c82831fe509d60208d85040301dc3ee40e78176151c0208d851a7608cc11782fd025a390c03b82b30ea503760208d850176151c02a8d3b1dd6039c0d790470ea608cc1178f1f002e00342708ea101ba0bf413a825d09c6062a073ceeb0082361405d854700aa34ec15682ab0552390c100822f03520bf436880290e3a3a840248051009a36dc7848e1901120cec1ca850301ce0204364900b0d5e1ec426c85568e3b01046c286d789c21b5a368ceeb01ba1b5a13dc081048f402c38e41859f9e091a06ec0411b0a01542708ea101ba09ec6db818503d21b42270c52d071e1382100c2a9055602ec2a380411b0a01540d88015001a01ec78f838f0a5a080475084e1805e14141e242019a7613840f486d11b6e037410046d18a5a01046c2838f005602240d986c920161b443d8809f1d22155c1d38cb31e1113860c2818904f613843abc1e705f915f62be81e688ab01046c283890eae15b21dfc38f06da3c7a0d9c02b02cf015404040bb82ce115472180411b0a02ec029805900b63aac78f8f831e5502ee1df80411b0a02ec0d9476b8056020222ac3bf0082361405d8db70056015c0408167a0161ec41df8f2f02ce3e04796445388620f260289052878b3fac04043bf878a0efc72143c582ce3cb40208d85071e3c7c3848f2a877f059c79680411b0a0e5c792838f1e3e3cac1ca8f091a7604a470c84330d6211bc1df83c508aa114c24c40bb82ce3cb40208d8501760e5c1c783951e4a3c7c7958f0900960f2413e836109be10cc37f8a00899f01040408d8481771dac0208d8501a2377c02a808101a2377c79781671e5a14a4363900b0f7e1ec47678e910aae3c2426784fd017609f41f28f248fc301046c281290f0d1dfe1148e928403080417e476b9e5e01046c280311e1200bc750852504fa3c943b583e501a2377a3b5c1671e5a00a40208d85005e3a840188f09005a38643bf8f310a023cbc29485570ed61eb23bfc525086e0a141b380ab03191d36292827c8a1b14a41ef901c82cf1f840208d850efe3c7c0b381bf871a2bfa0b3cf2f0efe3c7c29880411b0a016c7678ba91e12145c0b38eab043e14340cb8f250e0e402c13e81b3810200ac6db416797523c24797877f1e3e14c40208d8500b61f8469d807303663a840b3802f0e9a3c920d9c0510365059e28b827d1b6e3b3c0208d851d4200bc04086c90dea083c0f8855d02ce272c28781bf1e623bac1338e191963013c1aa427d809609f25d4cf2f0efe3c7c29880411b0a1f840188fc707be2bfe06c8f24959f0eec3b2873c8eff1dfc3f04a039d4206ce0dd81b293af14cc4eb47e18fc2377a500ce43025238624e6c4451ed91f863f0893b8e263baa41ac1c50a3209fc0c547e1808236143f087fb806200b47848e190fdb419c79547d384d21f4a3f0cecf1e5e088c0208d8500aa1f1c65a86ca8f8f01046c28081025a04bc7958e431c32)))) (q (q (ReplayFast.packedGroup 6 0xa24145804d03113a16429885709f53a0e48e891909f53a0612b86111f5d39ee25584af13391a6e31e869a9cf30c5479f8f4d04ae13ea733c5c70bc919263248e6681f33d3407c82fc9cef0c8418f8a949ce7095c17e4e5f9cbe0a3a37ac17f041d007600e812682d31eac37a81689ce301b40d64e6d89921a4a735c113026139a62e584fa9ccf191c27d4e65865a0bf2731c17903a506ae27d8e5d03560aea72fc2f70425397631c864309f50dc612983709cb705c40e94e57862a05fc0ee820c9ca717042e284fa81d70e14075453380be14ca23ac52f20490ea623a83a89b6f0c3c6db450d871614321edc52d07b51be60dd86f881730e1c05c4dcd89723d0a3f6c5011b991e461f987ec8db30c2c36c477f862a1e42339c0590efd094602f903082b3056412845738ce615ca6dcc30f1b71391618b8e449c530c4c71444e180ce13821aac03b06a91e76032879c85bf147c16f45bd80a216f23a7c0510e9d36e62568db89ca312b42f98db89c9f129c07e8313028939360ce8fec9c9718e4321858e9c93171c2c54e479e9e0ce206ec32b01b9120e1ce84a50905391630b86869c870bdc1758171041938a625781469c4f168c10845ab8b561a2a712c3330b8e1a521e5c63b20950f0619a84c90b161a5c2e1904a817f0cd405f42df809208240c642a787820f2c24c42a58a36373a087c2a705be0a92023c0472086043a711c0591d2538860358f968f6b019c3da4511807a14440b54e1f8d1e2a6270ec52f0aad386e2818fbe878f0f1c1c04e198092147c10481888fb7150c2e74533845214cc1f287da840b01ec1024df18e860ce21fdc38b07f537be32e8688878b00ac1e24ded843e3f2c4eb4deb8c7a11821a9c46506a537a619b889c9b8f14740228dc69bcb0e1c2968e909bc715d47e04ddf81aa08da1fcc3df07f1375e30685f89bab183434444f189e216ca6e9c04f1fe5374602d83749b9f15d47e94dcd8a5615626e5c17d0415372628e8dc7878e0d8a1d9c3910765371630a86889b8713a42d9409f8112027a1e2c05b09fe0e3c29683c48f771eec7c48fbe830b061437b4dc18a8206c26dfc7ab0aa91e3625983170f1936e604d81468b1f163c2cd84fa9b6f0fcc24f809b028e0efc3f64da7898e191409284649b4706842a74da18e561d126cec67b0af612626cdc4a30db1366608f8123004d365e25e86710276128c39c4d9583c608f23f6c49f0fd9364e2cc858d09f5361e25c84bd17211e0635f87809aef3bec6bb83891e191fee2018420844f12ac11387fa9a6f0c0c1218d369b0b1dd42134d3b8a4606321d4c47b0752107a69cc333047f18f42628696847708fc179823a9a6f075c0fe4cb98b3e0f4265bc4030e7532d60ce82be9967171c5d44cb1833a06d411c4ba986663dea0d7c54b035d2bfe300827094073eb47b582ba940307ac13740ef8bee03ba4e5c077035924ee28f8186906b18fc34b447d84e21c7c39285070e7e11f421047fb8b0a12ac34047f58b8e3fda3f6c39d07751f9630b86888fc706a47f647e18b3a164427d47dd86d211823e9c0a70fa51f660b882868fa7028c01347c782e2072a3d2c25305151e7e28e90528347068c15c43b7873a0eda3bcc6f10ef11e460b882888f0f102423143eb873a0faa3c1c21905411c762d08f628e33168c05582108e2715241bd470b9eb6113a36cc0fb02891b5e3f182708da30dac22746b7849e141a358c26503fd136618484a5013604040a444cf819208f222ac1bf02610efe3b286ec86cb1e0c3fa42338a92136a113c7e50eca0eea0dfc6e90dc103760ce8236819f01e47bf40bb80860622020c0cf008236141df80bb0d6206fc06e84551d9d06fe1b28e1901ba14442878f0919623cc205dc0bb019e106c78f8041037e361206ec22701ba3a840e28eeb0082361411980bb019e106c78f822701ba06ec7558539038a3bac35883bf0082361435b8f090712133c26c86c68d6f1fb411346b1844e01043fd8d848ab703b47c944e18a72065a26cc5d303321e1a1dfc0bb019e01041df8d84844f033c05d80411b0a089c1dfc05b08363c7a113c3bf044e3c7a077c0ef04b90efe26c8ea1008236142708029006200b478483bf1c3110be039842e89c301046c28f2d071e133c80587b11e5a01046c2838f0a5a156a26cc0411b0a089c78f805b09c23cb2229c0570101089e05d85450eaa033a06ec0bb019e106c06e421b866a132434b40dd9e3e086c75084531e5a03742878f310cb23caa06ec0bb1d9e033c06e8eab0082361402c822704363a84017845581021b2437a855d01a236da229c21b1d4202ec06780dd1d5601046c2805909c1089e06780bb0082361420d8f1f071e089c796441b80ea1342113c0bb0a7601046c2838d08a6115210dc0bb00823614113821b09a23c7c1c7838d1e5a3c9429d851907bb176c2b6421b844e02ec10d84d11e3d086e10d8e1906cb1f84067435588361ada10dc21b1e5a013441a86b10296033a10dc0cf0436052c358421b819e086c13f8354859f016481987068437033c10d8e43059e0d563f08e18859f089c0208d850176033c06e8eab00b20134076818b09fa0d9210dc0411b0a02ec06780dd1d5601640948e19009a086a113c0411b0a02ec06780dd1d560164006807500e23c7c72182271e5a0e3c167821b831613f410d4227819e) (q (ReplayFast.packedGroup 6 0x1a642304d5b9ab20e1c6ad4ec39d7e0e2476143619daa0e2476d404b80960d826a9d0a71a9f359c8548d789a9b354c6a683871a9d42c617882e9051142960ae90a4a15f0c4c52b4751881a1d42856c3951df142ae1828146a14f429c77f83891e2542a61c38d6ea14f0e3c1ca8eeea14b0d142a6902d1eea13ea851c5150a320a22025c0510095237624f849d11b913c627184f08397056c0e550a186c6004427d509f8152009a3a8c2550ea102ee28f80ba9b87137c6e150618c460a220e5c15d0395397e7858f21071e35d2323c51d06bd0cbe197864720c1013e1828303060e2542025c3150096013c72f509d85ee0bb4147509b8942127c5b95099863e0a82835c4b90891007600a801c844f161418882268c33183c30c4261866a098263ac4b318e940de09d8101206e403a6fdcdfb02a53fd6127906a927716f449d8ff507a94036080900d201d146e289851b0cc5425e0d281d09f97144c7aa41b585aa06740da80dc9cdb147c0c64dfb84ba0bf26d0c2d71cd90ad619a8f2f047e049a12ec2b504b9184e18f8da08bef169c309868684cf09a41338dfa84c319dc7a68fca84bb03c42fb825c827b04ec130813d029142562fd86849fc30c9c7f050938bf6355a82bc0fb20ad42462639016a11f093c6ab470d860209c212cc2590e1942360ab87d70329422e16f81d28daf1b5c810440f8c6e103c23045f58a9217d2844c0ff0ff540d634886272069421e0eb83090d65408618686809c9b137c28f806c89d713ac810470d85aa3932132c2c904e107ee38686b304ca07ea6eac3191ba9421618c82fca1070b5415d508182ea083a3c1c7830a0d36861638da09ed3159c7b4507f8ad607426abc30b1aae403a088c3350cee3d340888f62a0fb36743ed507185920a8a088c59502210f0e25884990786110235bc3250d6d41be23b86d8a0d703ec185813b20c609bc23b87369eb33d6436c50658db20c941278372a0c70c2c07d900d0db12bfe185900f1eb22bfa830c25b05753f8e1938fe10c5e046c7f142158cd208543354eb5866213bc27a85cd1d692f6626084c317b1417e164826e9fc313047f0505d869a109a82bc0ff13611ee631384c720ad16ae18c85aa8b131ee42c4505982b605740e64fed9fda247a6e2c4b31b8940d6171824d2069355e0808d56a0af11b480b50518b3e1a12826c31f06462d4a825c3cb0b4b12d42d24d3b839a34ec0e845a58b4a1a2e3098684858312d434586890b2616941605043834a0afa7d8c53f09f531d630a868484c731d463b86b283f30cb47d8413d84ce098c09e81f884c30c2413047378e461cda81cd03901b940fe2da85dea0730bdc72642319f921baa047c231011d40de37386eb0a0e1c8c50042618dce1bb4283870f04c134ee0218d3aa06b0aec0c7822a84c30b8c13081f8a06706740da8cb502960372818c1eb05cd40be12c82fc80930124814c5190315407612d901b8c1e1cca22ac0fb08a936866d0874a95ff040457f4da19b420ce2807c30b095204040a246b980a21ae2806c6eb0e4609ba6abcf5904e1186630c84fa8f5f12bc1898d571c510836108820d00921eba802c627054539a62e48e68a0070a2c026828888770d74082843aa0031bc43c24fff808a0f527e3cfc700860a1a795cf2b13f13ff624681529fe330d433f8c309fdf063c089829e9fdb22bc34f89249fd722cc34f89289d6b057c0ae82389cab3ad472a81f71b513f1e1438fc7031106860d0823a9fc318bc3484fd984a6186c30881aa8243048408e80269fab3f3403b82369fa312c479a4e738cf239ca7e6c23d046e3e462a387528fcb0c5c3f2457d89623e42047c08f0af93f2e25a868b0b2604427e4c6e3026906be19681ae91bf237c4718026906b0cbc41a4fc7850e148c1454fc3865a0aea7e0c079024d068e19681a29ccb094c7324fb994f21a7c53d4e918512147c743406d839a074c0368f7083fb3a440fe4f3588da3cd27dbc4c702a53ec6263812502a53eae2b585e69f4f3a440fc4d578de2355a7cec5c30d2906fe0df81389f2b12a47ca47b98f721eb27ccc4a9060a3e5607e81449f1b01a40368236822319d410d858b0992150c0884f8b81fa1fea7c4c36704f6012c1054f8389da13cc2e64f778e4e0a7a30fc3150c3e169c3434f3d86263cf2098c0f702613dd620786371ee718447444d6d870e35b27b5c2530571355e3f486809aab355c33f8d549ed3158427d4f5b85ee082a22ac31308aa3cf213cc27905f93d3e39386e69e9301ac0934f418c4e1a4279fc7730dc13cee03687529e73074c0e6806d1fcd10ae036842a85b70b6c19c41a38242068a798c7270dbd39e61998e789e5f18fc10d4e578b3a395a0d7c645024a0af20d6c1af0aa606b403b84669e5b046c317810e9e570b2c4f54f259faa1822217c4c9066a10ba78fc2f7051d3c36182830312993c262d08e449df7150c3264eeb82e2083a73cc5cb0b9239e2736c61b02f20a323d3c5a3041d0f062c585bf078104467a28110885f1e9c2178e6c9d9f167c3454eab8ad6177a750c67b03c20bf274ec31502fe186c1444e9b8c4e086a74cc17f0c360a3274bc56b02e20732749cd371d231c3c3764e8f816202fa109c3150b3a05fc10947a787061e9c03980be885f10bc3d3807702a503e617b82ed01f13a2e17b82ed05113a2612b85f89d0f) (ReplayFast.packedGroup 6 0x70c0dc81c705f60bbc17a82f919de332466e805f1a1a019c29c80b703260a4c14c8d3107ca150c11c8d2d043e275c383875b06ee38846458d230ca234bc145833709ab09ac5414377888a0ddc1ef90ce87cb19e433b864d08b6348a0c9cd0d05ea0be40c982bb0c86423467e8385219d064e6868cdd19920bec17a80e11a32035411b8c6b043a0f8454840b7838e33740e18cef066e071c0dc8cc9038633bc652829705ea0bec17c82b901aa08dc66e8c6b043a2a3202fc1c719ba06e466481c3016e017c06a8cc919de329414b82f905ea0ae417d8237033203840c941998cf619dc38d40b7838e06e466481c319de19ec17d82f50cee0be47d68d3105760a6405b80d5046e038438d81939a3231ac69683e5152102de0e38cdd0372332402fc21f043a34b420d8c6a8077070c0dc81c705ea0be426a85d3007633bc6648cdd00be32940c98d0d016e11a469882bb20da1bfa0c9c03b038e13542e981b9199233747de867700ce14e427086070c16275c128821705262e9422290231a5902de0e3803b1a45017e33d867700c6066414b89d70a4e064c8658d2c807713547de85d3038606e433d82f50cee0be402f803b057202dc29789cd0ab2328a4e6ce950a5e273464d8c5d151e32b414c8607032a327c10f841b19512a3e33b8469193e019c270860b13ae085c222902319512736297867b0cee156603181992026065c4eb8cf319ea085c86340b783720be417a81c300760ae426a805f1f7a19e433b8c97016e3b9466180650f3a0dd47eb8cd1088a19342a18db3199a317c1ef80d7198902de01d81b9192e070c65f82f905ea0ae426a805f208a0bec05b85490a8a334411c8ccd05362a3c1118cbc816f156403783450cf619e40ad84fb0a46333c05b8cd1053617ac4e645598a56334405bc469198d00ee0dc837d0f563d8401d85270a5e02dc772403b8372070c26a805f0ba619e433b855900763a546a38293174a318c2a4845f0c99318e7de85d313ae351c1498e95092e19e4248848b0cee1254631864d0a8603547c74c63888a0dd406a8c66974b070c5d280d518c52e9626a85d31fb60354637403b8ab206e40e184d500be3ef417a82f9174a330c1ba84451f52377c15d803a9bbf19ec17d82f50cee150c6ef85d49f5336cc65e403b8372388463981c3197e0df43d58fdf1ec233446638fa91982140c01d8f5f082611ba7d4c3c9202a104c66785010bd609ac3044ba58372033c22c8cc6816f0be417a81b903863eb415d8345008619ec33c848b092a056c84684fb1982148c0bc8ccf06aa31cc71080ed08b202da2acc5591f5a06e40e184d500be174c7d480d517493ea60dc8cc300c232f606a8c5e8ab306e40e184d500be174c2ac80d5174a330c0308c5e974b3a540338c66966333a40338cbe965b2ec45d283f317411ed666280671a0d1c6e2a285d48ab3071c0e1871b0cd1017e2e982f505f232f4669852f0ab20aec67282991fb6181c0ca805f19ae318433b841b166233842dc8b2c8ab3174c669805d19323ef42ac8fad19ad156633b84e10c0e182c10b8293088a408c67087b501aa318226ac1b9038e1ea426a8cdd197a14bc38b8ce30ab2140c66a901519b513563d481c30372071c1be8cef199241d46868fa90c560a6465284d5029631ac1f090cf81c23462866c67b0cf2056c84684fb19fa148c1aa8d2e9f53071c0e187a906fa43347d48ceea19b071c69881b9199219ec33b8217043e34b4863c5430ba9423633d867902b60d0c29284faa0eb071c83a8d3108d2348a83ac1c70372070c83a8cfd06760d146648cef0cf619e417a867705f2056c313853705320aec83684fb09fa147c2918d2b1a5e17ac8468d2d218e432e10b85d4a18f332414c853700de0654382878b139b2734319508d843e15c4846506d99920a6417d82f50a8a41b283ac345199233bc33d82fb092e19e424882f509160be40ad85250bea13ec69882bb0a8a0a64836c2391a5a087c5475025a04a1c5c69a4ee58a5a14bc6614ee399e2371c6754e799a4a371c68b4db39f7a174c74a8ccd0f1e330a50ccd0d19fa0e2461747498a06140468145118e921442507c1f302d5281e29d8547039d27961c283af0a123f5c0008fbe8a6b12c429a84408e0703f41188f948df70ff42d185e28dab19dc73c409f80d641a201ac03503e2027c36986d5099a1bec2ae46d384a2027c369870293a301640404451a0ea1142305c5390c151eee1da80370f7641b2023c6530aca144c28b8569008e431c4e889fb059627924f6c11b0e9527964f289ec93a3194c32786550a26159428b8569008e274486349e58c7e1a7c51449d19dca3b8a023ce4518ea17dc2d28a07127e279450c89d1141e040404d834d1c12011c6d950c98d422c72863c5650ad2289a862c0f7087d39d61c48e748927124c2448438a18712c421c4ee58cfe3b926bfcd7b0cfe35fa860c143217f3d7426550bd8b3e31d2825cc750436164c8254ec386661a5229fc53f06f51f262c987c89b830c2c0a2407380e6370275dcec3072a0e3c75d4e9785ae3a5a1fdc06107f542be18290ae8bef0c642fb4bd9897a2f6273dc4a11cf5366e1858d9a9ca30c3c7284a0380f2280a85dc327151942e66b383911af142de1878146a15f0c3c85750b581a20f5200ac015001a02ba859cdb9148542a62a684fa9db7))) (q (q (ReplayFast.packedGroup 6 0x31bc62b8081005a325413f82df008211d43d48fbd0c16111408d8cad00e23e5a2add08d0a86151474a8c671a2a404c64f824700e201643b58081189600b4045855b190514de0058e9500b2275c16787b120161dac29b8e23042e0d4c17d82ef0cee17442ec874d0ab3084416b874e8a6f31b40698c52859f0df40054197806227420c6c67b05f60bd433b8545083608dc2ea400b86a60714664803b185e0bec17782d7001632940c6819719fa01443a783771a1a0e3468c82518e9a37241084197985e01641a58a191a46195c32e8d311a5e0a7429b85eb1a8e1c143c586330c62111434787b31a59063616b81c5007630bc02c8cdd0cf619e40ad818d19fa00c404086c90d8e3d842e989d71a5a065c68683450a8a13ec27e903d08261344866817b002e043464541978c5634c432b8d22831b016466e908d0e9e0ddc0f48d0d0c56065c698400b86a60b5416b81c5007630bc0058251059e063229cc0ed0db9063669184590dfe3f0426f800f03190b3e01d8353038a0b5461782d7001609441a28cc900b2337433d867902b607a40ba856309f509466178cfd0062332466e8d0d143214e42ac8c6b059e09422acc03100e2274436486c71ec23ef430584451f2e322c1aa8d230cba34ba005ccc900b23374846874f03d2002c0cbc5430ab1002e66483771a1a42340288cdd05f60bbc2a781970422372468c838d0016052c635419786ee3434846852700a20d0c0ad820901be016466e86771a320e340058c6b00e2022c01380ed191600b404086c70ba6179c80381968ac715142accded1a590dde84685451a5a07a402c8ded19b90d4e01d835303a1039601d8081143204bc1e480e51a450d4e2b1815b0a3213541a98377007619ec33c82f505f2423427d85fd1986181c02e86530576345414c85588c0f37a466b45fd8bfa0e242b588d48bfb17f46828cd50ca601746f445fd8bfa33021a9c35306ee00ec0ad8c2f0a32158c84684d50cf619e427d8607186e1b6c329805c8db737a46114607984217f617a82f90c4e0a6415d85598ad6226226ac67b0cf20d147d844698cf6125c248848b1a0a33dc1a285f4886f04bc64343e5a02241021bbc37719ce42341a9856319dd0dde01d81d1007630941bb8ce9071232fc17d82f502b6146466983e50ac214ec11c8cf3043e2aaa1f2ccd3197e19ec17d867905ea13ec1f2823919e6087c43243e58ad619dc7c143778cf619e40ad834506a633bc28c8fb086a700ec2a881d08467331466083c71995070e6848cfb1a4e1514846419388ae1932072c433191502de27f8554813b30dc68a83891a09017e6108cc30712330202ecc2d1a120e2467d403b8372070c01d805f03260274119805d05f20bd415c8679092219dc24a8ee508c60f94326854319da34241c58cc71cf21354072405d88d2017484683c9086602dc6748377193d02de234805d086640541c580b70a863b942aa87a90ba60d4c6698cbf19e62cc44eb435381ca325c0958c7281cb019c3c98c9913ae32a202ecee501ca0e1c64e8cc119ce01742e987a90ca209ae3a4855481cb3b942ac409d8326017c01d81c30372071c2488495013a3b9423580e504d60d4c21b855999d2330c64f8cf700ba140c8084437870e32746608ce700ba0a5c2238705025611bc3c58c7f0c6610d42f58d0286a734541c38d0484d7124424a846b07924054209843304d633d4656812b192909ae17782f905160bd415c826b197e326c6748c7d053a111c56880fb12f509ae7728353192e330c6398ccf0536111c1358ad086a70a641a98cab18e2327c280826b0bd61f34303435380ba1c143c58353088e0dde0958c8286a70a6433a812b169a2b4431985fd1925039677283e50ab20f246748c9f0256320c21b8666813b064c248849506a6064c02f803b038606e4070806f068a010c33d82fb092e0bd433b82f9092a056c06d80d5046e024401380e501ea065404e871b06ed027619d8391194233146758c4d18d2018c02e8157006e022404e43779982312467c8c651a02022429941958a4a1cd20c9c1930e120ddc0c98fad068a017c0e181b9038e19ec33c815b0cce148c27d85270a8a331c66d8ced1a52349c67d8299043e140c808819486ef0be417a81b90386064c7d682bb05f619dc84685450472331c66d8ced1a52349c14c821f1c3d064e02f803b038606e41bb8193139a0f2422d84330eb5064e17a82f903260aec71086db0eb6273607087b58f6a0e2c1c88cf68f6b341c1c38cf88eb73b9402182fb05de0be429283c906c64054209828b031a1c6405582110b02371c3ad838b1a4202dc77187b5198a321468f82990bd6351c13587cc8eb70bbc17c828b05ea0aec6748cc31a2a320c689829904d62b5236dcee507ca34242acc38b198e33b46948e7900ce3f6c26ac4ff2021064e0c9837687cb34241c38cfa86ef34241c580e11a2d064e17d82f5032633a466b8cc306ee150c11c8d11043e335c67482ef05f219443218d131c420cdc641828b09a90dde8468cf70722341c19b80d70db6319a0c9cee50cf219dc1c3838b032642343268cc10526194430380b72021064e321854309be010c17d82ef05f23884328828b031a07a405b819319aa33646e3827d0421064e77285550f5a3f3c1258337197e33cc5988dec816f13fc28087491a3e371c69a405f8076) (ReplayFast.packedGroup 6 0xac6178063184e140c02d852d184606dc612833d0cf219d433b84df0a3e148c0bd8179186230d481287ab1ec20d5460e800706ea11140028c1f0f3a30dc326819d066e3fc412885df173100167b08355183a3f7c03880ed186e04342f584130c0a0d447af8583000a1e8a003c52d00ca001c29c8c1e8003002c0dd803b005630bc281805b0a5a0f6c1d987ab0f52305c7b08fbd01ca30cc05c89e50002147c61840b98a8e19ec33b83e10baa08d460c40018a5a19ec33a8e9f13ca000461880b91c35039600581bb007600ac617850307b61ea47de87ab1ec214b41d98c1700b619ec33a83df0a1a27940008c31048e386a05cc2090171018e02d800b037600ec0158c2f0cf619e41a18525211a3f4c2a58c33186e0df43d48fbd0f1e1e7460c814b183d00b600581b705de0be4016405b801606ec01d802b185e0da40db82ef05f20e1c7e28c27185630b4016c02d079100ae1b4800b036e06ec01d82ef05f2018c015838d14320f246918d19005b10c4219828b036500ae00581bb00c6016c1b4867b0cf2039c1a185251fa634b40d387590eba1dbc36780e5005600b46278c8b1a461d342198d1904f60e9c1fc41a780c6002c0dd80e7211a152c698867b0cf20d0c2928fd31a5a1e3c3ce8c6b02963292073c00b0376018c66e81b719de016c1b48cfd0062039436386cb1f7a3f3c0738d2d0a621e3c7eb8c6b07be036468c40e5801606ec0db80e519dd039e33d86770a8e41542ea40b9874e16ca031c38f06fa02e40058063211a152c0d381a50cf619e429283431fa60e3c29687a91f7a374422287b12016039c1c7852d00b61ea47de8fd707be0f840968c6d029632a2073c05b010200ac01681c30226049c07380ed0e9a32120e1c1c318ae1e7461f41c383861e743a68d2083871d3465040e7987a3e5c61f40b98016018c33d86790a4a0d0c7e98051071e14b402d81b719e60df43d48fbd1fae0f7c675874d1b92311c1e28cf080c70e3c296805b001606dc03180e719cd018e031838f0a5a016c33681c3006209ac60a812f017109ae135828500620e3c296805b0cda04bc60980b99bca02e43d587a91ec23ef429b8e1b1ba212942018421073a12fc1f1426b8a4619e433a8625082637947ab85368387018c681812f025a33ec63f8c9d086a1bf2038c6790cee152c15b864c80c70e3c296805b001606dc03187170f523ef46e88fd7088a339c33d8677025e04b463f8c9d082e01dc0768127029640cc0d28c650baa0f9c6804063871e016c018904920f5002e01d83530016018c610807119820e54663865d199e195c66887ed0f561ec47b0900b0a6e104c018835518e6013413f810d01da114c64b40718076018c610835300160bec177852500e2330c0e18cc5078e09f42ac41c389220d0c0ad8525091619ec24b85f519a20e5c663865d032a333c63987ed005a1ec480581290102325c0298f8680e300ec0318c2106a6002c663852500e2331413e83c718860f1466540718cba333c280838f00b64234028850d07b633343d487b10a863ef48058cd10f3a020464b802d18e609fc2198fe880c701c401d800b03861ea42e98c2300c630a403389d71866138410b82510a8630dc8098c1f1d2a052c60c42518cf619dc2ea406380e200ec611800b03861ea42e98e95183201d420d8c3313ae018c60f8f871859070e038803b06a6002c29785550a0230d432e8c2c80e3002c03885d30f52070c1c782ce838701c42e987a90e023d84005835304d60a04128834b1a2e070c1cb8f80850311d4128c2510cf219d414085230c4a104c67d85378a060e5481e447588ea13fc1e38d2488eb14bc2aa426b80e2174c3d487072016002c29783530cba09ac2aa805909fe14040458d35072e1dac1108c5484d70d4c32e80710ba61ea400582518a5e09aa123c3a70a3e071610485b280e30164005835300e20e5c1ca838f05ae07120ccccd91d2a275c0cc41c5838a33540d98cd8838b3a544eb8199036633dc0c68d008367065c3a741999a3a341c20d8c68832f014417d82ef04a1022e27f85011a6a0f1c68f407180160d4c045819700e21f020cbc0310365022e005808b048e1ec4805819700e30164005808b038a1ec480587a91f7a275c74a852f1a8e0a4c71182171a02319423a9013193a01c40cc8cf70c1611147cb8081005a31fa23acd010cf619dc8638d04848f1d2470e41c58a5e01640738cd48367140c33c86750502148c31284131ebe3d5c70e408b80160d4c846808b036607142a28f8119c107160d98cd720f6338c29286790cea0a04312843119b506ce84680590f521ec47de900b038a33842a2854319ae339474f90131932052c63083e1036633643a68c44838b19cc63087b120160164040802b01a23112045c059001614bc1a981c513ae14dc045828104fe34f46488501005a155c74689d0811701644eb8e9518da14941a1852f1a8e19ec24b84910916056c2a78d3f0bea3444123876b18a60b7c69984750f523ef4305811b195201c4045454f80b2275c74a8c6d211a189c809854f195201d40458c53048e1daa045c05905be022c6998f9308ea03b43d88c91201641ca29bc00b06a614bc02c8d471d2a14dc84685430ab6388c10b82470ac6404c3b586770ba20b5c1a981c50c0e052c2fe8c388c0f30fc2fec2df0bcd158e02c876b0526)) (q (ReplayFast.packedGroup 6 0x3f14615838f1a0d00ee00280311f8a00ec1c7838700ae309a01dc00500623f146148d07072a00ac67b4031807601a4035849105ea054a016c5dd0ad9002e6868cfd070a3462002c005006200040164007843e2772002c0070016001467e800b02b6149402d8cc900020ddc2de4005800e0e5c0318345000219ec24b84910916056c00285bd0a4a1ae48468381079207a402d85f504be149c2a283a7082601bc0388d271a7e10c469e85eb0c121f142e990130e1232a2038d08d0a4e155402c8381074e00042de81e90f561ea439885d31ef20da40cc8491068a056c245867b092e14942fa83c7008234948098709194d01be1198ccd0ae2162405b4005800233ec0378d03000a3304823807b205a0a4c268844508ae340468285290aaa17ac08b40058a5e01642aa87a90ba6351c1498709000a327414e8d0480df0d141b4867b0cf2056c291865d00b613ec2348ce71982149c1f24063800e0d141b480010cf6125c24882f509160be40ad84fd09fe016c2fa823300c633ec3a484690cba0aec6738cd505320cdc4f4406380021ae41e4861d011500c6003800b000230bc61386b9079200c4280861d186900c60ad8007184e14942488345091619ec24b85f5186e002c0188c2e80af00ac61540318792104c846852700021ae412f8c2d086230d42f586091fbe36fa015c001032e16f2003c3450cf60bec24b867909220bd4245867705f2056c19d80070a060e54018805b0bea13ec29385450056014c03c807500de0de460f82c3048230646108c3718660a74114815715262a4454c819b0b6e18a43eb402b800e0e540ad803100b600ec61086790cf60d1427d85450922122c24b85f5186e30b400082f505f21c2460f82c3053a30cc61082fb05ea08e40158c22807700043db4031800e0e54291851f09be140c19d82f505f21d543e7805300f201ec0378c1f184230b46188c35183214bc0c68c330ae208a40188c370cae0ae4002403182ae17ac14e84dd20ee066a003c0010016001c617802d80de1eda005c15b0a321352003c00105f60bd469180070cae34c43848ca50016411c664829d031a34b466e82390057087c4ec400b8cae0bd417c90190585001e38480e4800b19e433b8549032500060059019000a000400581bb007630a46868397072a341c684802d19ed0016000800b036e06ec002807100ae33a468680070a4605ec0bc8d1301720df43d58f610a6e0d542098fe91905001e038800b0376000402b8d0d0a06001c6838cd7036e0014018802b0132039c07480631a221b343d8900b010201540698c6680c719ec33c8fd300c6335a074cd0f0cf6125c33c848b18960f643dd81f5076a34444268fd281cf002c0008057037634340db8ce900e2001417d82ef04220df43d58f610a6e04b4209812f193e40ac6414099801606ec00080571a1a06dc674800500e200c401d867b0cea02643d58f610a6e386c0968413074e04bc64f85b31906396c0b98fe88133000402b800b03760df4686405782b6002c02d817902f6148c2a68071005600140db809900ae002c0dd81b7000a056c02d8523005615340bd817901320396677812d1949015e0728c9b00ae0922072c0b9025a32aa05cc37d0f563d8429b8355025a104c0858c708133122c24a86ff087233b47f4843680e300ac0028001001606dc67b8ce70a9a04b464e86ff19f500ae00380010016056c292805b1a0e00b46844007800a000400581b702b6001c291805b19d201c40158cf680e3056c00580070a46016c00080711a1e06ec68680050cf619d404c83a7076216cc1048c4a8133140c01880e91f7d01c600581bb0002056c003852300b60fbc33d84970cf2122c2c0807107a233dc1d788c917423f4c2f04071800a002c000815b000e148c02d81b719d200ae0968c9f025e342464184310df9001e00590190056160400380050002002c0db81bb19d2343481287ab1ec204bc6848c83032a33dc018809880570014000800b036e056c01580510a4a016c674812d193e04bc6848c8308663ed2015c02b000e001400581b700e2147c0bd817919e233fc69a90250f563d8429b8355025a104c6478fe9194d01c60158007000a0004005867b0cea056c02d8d1319ee1c5c01883b30f56312c7b08fbb074e0714687405b8cf619e41a290a88057000400581bb0cf619e40ad8d0d1a560d142a6805a800f0014000800b036e06ec33d867902b6149c846800700563434695834500b7147c27d402b801606ec0db8001000a149c846815b000e19ec33c852b0056016c28f84fb068a018e6f48ce880b733c4020812d1a4a0194653402b800219ec24b84910916056c66b8ce519be0d1428f85f4800f001c6738cfd19ee14ac682812d193a117c03840078a4e133401883af1f7e3d843d5837d19de343403d812d1a463e9465240058002002c01d90191851000602d800b037600ec0158c2f0a5a018c6138503203e056c33c867b000a00ec005802b037630bc02d8063184e00046158007183e039405c84fb004a01dc06c8127183206743c78251186502e62a38c330f1e02e2072c52d088a0dd403080b981b23062032c45b00e1001e002805b001606ec01d802b185e14b461181b7184a19ec33c867702b601943ce8e9f06ea30dc222854b0c9a13ec0ce833704a2231c43185b91865001600581bb0076) (ReplayFast.packedGroup 6 0x22a04cc099124611bc7f5813f866a08fa029c8b3021a21fc48e82d70ad6234c029833700fe248c03c81390dc21ba479e881880a70d141a18e5b00a6074442b824310d6067444982cb016f02dc1b08d60821b248c4598307123a04342b580eb059a0ce43a286e3022f01e41a2834302723aec469410d924622cc183866f123a01e4075881902763cf43738feb066e1c9c7248f2f043621ac4498627049e1e0a075c321064621ac724892881d31e3408440e785960b34449887f04a602e2072c73704dd02760128013020d01e640c80fb10fe20e403c88b281170b2c449407981ee13cc272801306860d240108079013a248c16b861d08820a347f58485096205c441a88e3015e16cc42b88930116026c1658db081a712d43f240b98c2e0c5c14540b79ab60e3c1ca8ed0813b0d0c1a486210966110204cc00711a5022e491858510ad020616b8171051901ee40488c90136212a03cc0fd11fd01c63b386e680cf16146db405b81fa430202cc3f3114500f63788482806b0d1c1a18cb8805b3b1472c81f71b5500a634e88c0800f0d0c01a80670052016c2b588b90686001c02d803500ce00a40e4803d066e00b201eced3070a3b7201ac007068a016c01a8ea903823c4c1a1803d1ddd00d61a283431dde016473f800700ce3c2c76080db006a0ec46da406781c2001a02cc34506863bbc02d8007038e016202dc0070036004c04340599e2600f61c880e11e1500b676483851d7900a60148ef9070e3c82014c38b070a3bfa003c4ed09ca0d141a18071000e429c01e8029005a019c03d8079005e20e402c83891e023c0c28581f30a6215c402d816b0de61bdc3df8fcf0b761a84122405989da0d1400d8f1500b207cc3a981b110560cac0ee823d01a6083a03dc07106860d1400390a709ca13b401e802d0026062c722883d10721a8c4194059868a0d0c7778ea91e2a3c5c02c81f30a22275a01ec343068a001c853856b007901e60038345068639d473f4067800e0d141a18ebd07123b0201ec067007a01e4276807109e622e435089310596226431f8fa30b9e03640da406780f201cc1a28343000e429c32a821a807b001c1a283431db20e24769400780ce19f4003807109ca004c1a18d67010217742ed856b1c8a35ec6a88d7d031614242b88d49007a07cc2c387bd0d76283a033c345011602644948067121a01ec6b740998116248c0038071010217742ed8d7f1afa193c3478d808117022c1a2869d0d46231c03388ad1ade0dac451408b907a001c2b58081868a0d0c6a7407b86d623ca03cc4f309da139427b8e82800f0d140038d6f06d623d2003c91109da0d14279834900f2360423084c50b9a001c6be407989ca13b427984f70c7a3a0c039c9310d4222e2033c4c500cd01c61a2834300e2359c6b783851ae901c61a2834300e20e341c98eee80e30d141a18ef907123c2a01ac0db01aa36d401a8ddc80df0e546b6406984a60c543ec4067868a0d246f540638dd61dd420f40618bba083a02fc5750af208f202ec4df09d216c202dc2170446087c6ed80731d4d015602a83970101014e75d8d4c809b143c0f881850ab9012632084608077168c1c0403187de179a002c06107c203aa000c005000219d433b8a0914161a7c4f7402b945627fc4fc869d13f9001e3478930800b0004002803100561464003838100ba194c04e804900a600a4026803b1866017c618805b0cb230d202fc67b0cea17742d6405b8d1e016a01dc031000e0e04024802b000a0174029804d000214640148653013a19ec33a83891a021a3c01d8d0300c616b402f40638bba017e02d8cfe807700c40038381009200ac002805d00a6000428c80290ca6027432e803a80b719d433b867f0abe3042029c053071a0e2467c405398560e14613404d8062001c1c08049000a017401580010a32197c32c815b0cf219ec27d8653013a19d4014802d0076308c6128ff1066e2302024c031000e0e04002802b0002146402e8653013a19ec33c86750cee056c6148cf70726341c0148d110d1e01242a084fb0cb200b449b8d130cfe343a024c031000e0e04002802b0002146402e8653013a30a467b83931a0e00a4688868f00be344417d82f50cee08e48138cd6807719dc1c48d0119aa339c347833713fd00a629d83dc800f00ac00085190062001402983c900ba194c248849508de11ac22286590cbe027417d82f5005201348158189007607a42b686ef0a76017c11c8007185233a42218d12800f0124619800718450126033806e805300ac018800500a60f2402e805b05de197c00085190cb20e9c33d867905f2056c1459029030e0124009802903d200ec27d86ef0a4e14ec06c805f00c60164037806880c7305c61186d31831016e00084970916016a029c001092e122c031805300b70f4c70c83d080a7016c0158001009a14640c480ab00620014031805b005600040269029020614640c481e905f6125c0ad803b0ada1bbc276853b00be0364048802700a601a40378c331bda308a037c3891a0237b466a40699a2237b466b406380b600ac000827505664234833853d0cc900ee0008497091600ec2de83d30bba0f6202dc02b00620014000848b092a016c35c813f00b9016e177848b05f2125430e843d0cbe0a2a01dc2fb05de389a015c03b0062001450c8c2f1a1a0e340158d1880af))))) (q (q (q (ReplayFast.packedGroup 6 0x31f417e830b0276093c1d483af063a05746f98c7b06620cd40a8886f1b7a089410e86b31be10ebe19a88c2875303ec011801106ee041c1be815f02c231f417e831d02ba37cc0ad8de718f60c2c09d824f07520ebc45e8f3d0dce141c0ae83b31be50ebe1be802300220ddc08380fb18f6056c6f3815d1be6057c0b08c7d05fa0ea418e830b0276093c6e283af0bf61a2424d86d90dce141c1d9c33102a221841128dbc875f093c6ab88a487530c7418580fb049e057c0ad869f0d420ea4373871f0e821b640a0870d0672126c04985fb03e21a24105885a87531a7c18e830b0276093c28383a90dd21d0c19c82190662219a1d4c30b01f61b648078141093612b40f7891f1b8a3d8c46c884f0b4624021bcc2c906f10df6164837706f30b2c43a43778022008c0b0815b05120a1c30e810886eb1a8434f891e86c3093c83843558c7618d40e18c7486a716341a98f7b090a123c7b182ed0afd0d4e17482f31ec612242bf412f858e423a095c12b1a8a38cc0978de0825704ac6a1812d1c0104ae09581291ab90d4611e8223046d0d2632281b4868f08c479e434584a61f8a1a1c1b91e750cde25680fd006a0d3437686eb0eca1dd41dc847b083d0bd60f287c885730c8c1908b5705722a5a167c34d094a109a160c4a5069a0ef215ccb2712fe0ae410d863d16950ae65a784a30d462d5415c8d9b1f322b543c68b4685732cfc25f88950dd21e5c26583f30436162c59b86350b4a0912159c1dd05650ade0ee8f6f056708dc7a5801304150a6e21e8dd30871022e07e808a813312a40808098840f0ab473842038406081c17e429785360a5c75242999c620a6471542a58d12121434b8f4d04650a16510828193f61a8c513427f863237542fb8f630b2a06c213dc5750a8a06c213acdc518ea0bac1748faf0d2a170c0e14007800e412a135c0072141094600386188243001c0904249800e0b02123c0071fb109160038e688483001c36a40f9800e03e211cc007078108d600386488467001c1e54229800e392a111c0071b9d087e00382a48413001c3f041ab800e06aa0e4c0071ca5071e0038e5c838b001c6cc41c3800e364a0e0c0070b1d06fe00387d28377001c7ee41b3800e3f4a0d8c00709f5009e0038026832b28e44b6809b15dd050e00381cb1ed1014e0008053195e31140fb8cde80e715040e08f3a80b3421c3a1400b8f6a002a02bc0571a3230bc1c68d0c80a7000402c8053197501660f981f118a1014e0fa8c40806b03f40a1402985ee0bb41434021800e029484f4013800e147c6e74007800e004c010402581920cc47b7400780420094014800711461a8447c40298042009400380290042009425d803500a6009401a8059090a008446e80070d421f9447583f30329016601084bb004a001c039849b036600d402c86a1104e23ac0d883f3217e3cca02cc025036600d401084bb00a7016402941b380420094003802880e7009401080071e8a19d40144025804a01cc010401b8662133a009c01b002600a20d8c0fd1211069e1878f9483370e2c1cb8d62832f100c07e83a90e75014e029800700522284403801302f622a443b805b1e12026c424419591f2209c44484bb02f5064e85f8db8831712f40bd4029805224dc35188c680531a8401440258042006e19a823f1e5e001c19a84c909e613b4012801b024e054c2c580c90b9d055e251817a81d742fc807407b871e3592003c157027e03ac0c58007033600d4404830500f5062e075818a82e73e5407e81be81d7055c009819b01d6194410d40eb82ae004c0ca819701d6128c009813f02ae12ec1fa84cb0f2a1e5c3b386e91e6603dc0b986a3122a239c1b5839d0326162a075c6a31041004e012801306860d24259861501d501ee02988cf1196233446484b907e6132c3cb86e9028e403c03d8f0910f1066e00381978d46235a0cac6a311ed06361b583e8830f0c140c2c4cb1eba3e520abc18707fa055c0c688a3030a228444e839d000e11b419a88ad06d6065c0ca88768333195c10d419789760d0c1a4878d0c3a2304403831309961e543cb87670dd20fa40a285b501ee3dec2428440832b12ec0bd8806832716d41f4418d913a001c0c5c13f08dd061e0ab88a3066a08fc456889d06d60cd411f88ad1e5e22341a2802500360ad408d8e3a830b128424f88c1006a22820bdc4cb1eba366a0b9c343069205ae258844082af228c1fa889c821b046c381409d849e418a03cc0fb0269016602c88a080a7128c24f880c8043027440c8013004a008400d891d00a600d446f83430692039c42b80af0136234c03c84b301d71e34083844080f301e40128013068623fc084834d1b19039e18c85a10d0d027640c88b300f20c1400980250042006c48e8053006a237c25681450dd61dd42fd809d01d612cc47f905d11a502764598053058a185c04e80e681d7206445980eb00f20c1400980250042006c48e8053006a237c25681450dd21d0c27984ed09ca13dc19c810d10d6090c742811786321c72086c81900f222cc1828013004a008400d891d00a600d446f84ad028a17ec37587230c2e21fc139870d02c6093c41c88930ad6067416a81cc81d703ac48e403587fa12d401a4099a01e022e3bc842080a720e404c80531166043443f891d05ae15ac49180790c3a206479e86eb1fd61b8c33181170c7e) (q (ReplayFast.packedGroup 6 0x12bc337813b06820cf419f8450884b031419d83410202109221ec4c70112054a21bc6a1116d10d619a823f11dd108e19d8341093a107a210cf3f0269071e26188f0818b071c40b8813100a1a8409f882481830314060801e88370cec1a0833f093a0ad21fcc6a30d4224d20e3c81707f2204440281c70d4220920e3c8050d46207c10d81c710390fe640b83f90d4220121fcc825102e127425c833b06820cf410d862720d61df435e87730f32107c26580ff10020fe440f831704c2202c1f9880e87f3205c351880487cf1dec313906a87cb040420f43e386820cf419f84bf07d21e04224424786820cf412343db873e008a1aac5e30c1a0542154c76707d1091e12382a8856b0f8c20f42b1860a0b342f986d8853b046c1d4406386760d0425480fd00c63e6213fc253035d09ee3b283bc84eb131c3c3426d884611cc213417582ea159c0e9425183ba0544755820c84931b647a78360848f0cfc1a08738848b0cac65842398b42178a11ac3cb201108ce0f180908453032411d422584da05b6792816c819714142aa40118022032a105c01107b508260088274835300440d44203802209ea0e4c01104fd071e00883548043004401040078022001a0e2c01104a1048600881208387004412441c18022091a0dfc011048906c600882388357004411a4189802208ca0afc01104510576008820882b700440d5415180220722083c011038d022600881c480a700440e1404180220702013c011037d008e00881b0803f0044013401984060622008c01102be007c011815b04160c640ae8041039e035400c8088808300442b5829c804700440ae815b01b603440e7856b00320542008c8310022008c15a883b05621ffc0208319062e3cbc029882f05b2089408380fb1be90ad641886a3106d014e41488310486014c41640198032008c15a415189ea13bc27384f902a23a0a158c2b1106d0f8604d8e931b710ad615a80be811302247f643759dae3ba41c88ede82c30cc41ba40898112058446143df8dd21f7c3408a79138236e45e54259a08e3b6a066c5e50aea179a065c0cd0196009c090825887bb15ac1e0c1d100860732028c05107810af631c825b05790f6e259861518ea16642c686890cc20bac2af873303610f6628a85130d090f2e007800d024d0ade35c83d483530cac0ee8237035219d418c82b7205e06fa15bc3190cea0cac0ee8fa1056d09d61aa861504e90f1e19582f704b60d42123c2d3048d080e0008202806b12a401a406f872201ba1e0c0010df10bce2eb8fca843b12cc10e40f985e603e21d9c30f206d07ee18481fa827b0c3c09e41ab865606aa123c32b048d012e323804a87530c0430943798a263932088c319022103e617d80f886ef02ac3d343758cea4212173c2c7049e1c3215dc2c71ca105460a888b485631a8441f42998bb208ea14bc305095a0512147c0fb068d09ae147865d050d09a632b86510519099e201809883eb090c19c41cb896a4142016c2431ca1007e01682d705aa007c4228875111622bc184824f100604ec6cd86c100a621840eb832505ce19c40e588c280a705740af8331075d007e01682d7058a007c42981cb03e9007e011802d00220b5c08382c509ea13bc273815d003213e40ad801f00a6072c0fa887b102a03ec741856b039e036c07088d10bce167c13588df0136363c6c683911b2107d60ae815b0d422214411892d01f6366c2b586eb039e1b8c09cc07f0271072e0ae80190046056c15a821b017e195406a81ce80a700b416b831b0082014a0b0c69d11790546350892c81131a8c350893280a70dd449286a31265010633b83351e9900b682c856b039605740af80d5005a0a641988236805b41640e5856b00a6036c06a80e109ea139c0ae815f005a3a8c6d48eaf1bb202242998eb7008216bc2d884b50d120ba411b8de28083056c72a8858805b41640e5856b00a6035407084f509ce0574008802302c2056c01685af0b6212d434487e505d2089408390830c8a00241338880805b41640e5856b00a6038406d815d0022008c0ad81f50ca605441348225051a3914084906708da0f541d482b107820a5c717802d0082111c4474269a0b2194c0ae8161065a420a0a8c15d02c2056c4228151059a420c858884083eb41640e5856b00a6035407080db10b2139c008826920a63b340ad81f518ea0eca134d0590ad6072c0b0815b07aa3b340fa83c11c8a08940d7800904d22202112c3790449014e06a80e101b613d4273815d0022057c0b086590c9e014c1bb86170c3a0ba42d79053046e0aec1ea82991d6205441e08ecc82a32114165884280a705740b0821b1d6a0a64029867502a20ba434182bb07963ac41bcc379078d0f2e0ad8841044a39520a8c15f02c20bf419681511129014e27a8eb50532139c2d7831b10b2057c0b0815b1caa014c1bc82fd065a21c41e3c2cd11150a7645a892b0d46246214cc86d10b2090c45a4297878e0a5c14c8e2c852f0a7414b8ea2878f3ae414b8e30878b12bc36c43c19256161447243b3a0b215ac33f892a83eb0ecc0fb81f51cc10ece6d281f31b590ebe06482368753057400c802302c23f0c093437d8c5e0d8218ec24f15fd08961bc8870843b185479a415186ee054441790590ad622020a8c1510ffe41642b5881a82a3057c0b0802300220ddc083837d01f6) (ReplayFast.packedGroup 6 0xe7433883290b72132c3ca87970f321fac3b386e30d220fac1f4862701620da40fc89770a4225a408580ff059204d40898fb708d6119c1748401090e37bc63c87388113082c09f849f011202845c08a4d16ee12f40bec09b00b505562228db6814312ec24f84cb02f61e5c37487631b7228d4722878d0b02293c1db834d1491022609f849f09ba3c2407385fb01122e040c58adc8113127c25d84cb02f602243ca8ae903f21d9c2dc82ae81130e7425d849f099605ec3ca87970eee2b7c5748873159a1fac3b386e90ee603f401a8f95065216e46cb869107d6109c04b809505ba1014203862d016a0ed41a78573086900de4c8849f16fa12ec01b8a551b6e026c2c0805b18ea2e1201bc13f0ba204fc05084bb0276127c265817b0f2a1e5c3b18ae5093e19f47ba86170fca39141af8487091216041db8791006e024c04440a18b722e6a044c6410ece0e7425d81e9093e131c1f583e901620da4235811f07fe022468d8f271e5205f439d85eb014210540aa452381fa2b7a290ce451eea185c2cc858d00a60fb42af866305ae24e2157c0b107d5081610282af055a119a1f5c4bb07d51466313846089ab0c941244463a07613542e743838706118a28ac1cf140e3dc2289c1711d163d1a288c5e5019a1752286c6550bcd142e3618338861b0c34185899281d7128c0754265849e03ec132450996e61a745ba450395d21a7457345018a021a843518c108a032e6c34e8b9889f726445c28e4f173113e65c489951c9e2e7205cc6170172400c7da44f78c36159433544f583c2008a1afc4511c89012e1af85210095084e78f821289e70c7c1908a9089df3e5458544ed881211b46d3449d894612744c544e788da4244262c46d0c821312056c35d015a0f52272cb8915d2403c4ca43c98792083a270cb5f130a403c56c416183ba058226ec5a118e90c76163831c89af2bb44cc8101175913560f0821089a71a8c5e744d180f627ba13fc2d304fd133e2d48597004509d6236827484f3000413c407b9aee01bc03d8eec899b0c8c19490ba8113048c04481bb0121131620481c507da0d6c86144a18b423d2a24bc49d093e2efa24ac5c70d3506ae0d58e2489230b2c1668ad089170c646e2447b848e08da128c3190b42039c2fb860d04a10d4e2e3835319661214712863b0c6a11a4029868a88eb17dc0c4446983123b0a22bc5f7039237540df863b1d85114e07f813488a3169c2ca802288932e343508c06886f189c1d443b9869a0ee221ac42300c510962b5866280c7018c3c4442380c61ad220dc0630d5d077e0ef812087f303ec07e8b0487cf129c300902087c70cc40a943bd864a0d821a0c6a317190cfe587833d9b3626e219dc69d0d462e42172cb8f0d423022170c58507c109ee2c0828902c607fa123c0f100ee049a0e3c5432076391203ac54900e9031618c85ab06be191c290868680c7091c03180c5038e128c09d8341067e231433884bd0d3a10dc39d88bf0dce0b8413d88a685c3031425990bd022e227c6dc884684f703140e3813b01fa106a123c1c7048e12e425d8434848f09ec031868d027e086c0d8863b008e01d417088ab018a04ec0e384a30436189c12342e189ae134c19e866f0d4e3d9c3d685551a1501d67b68fad00ea02fa13dc063116d096e31f8835091a096c7fc8ff70b8616fc029868b0045096e12d8dd680c7071c35186a104f60c7c031845107f1018e18f82e100c60b94797889685cb0c7c1908f2f1c92217a031c0c5038e128c09d833b06820cfc4978063122e0b9425c84b318ea42f439d81170b0223a43b0844910b9018e031842484f7071c35086a304f50bc633a87e51c8a0c5c30b8487090a16642c682a503120bc42fc86930b86014a172c0c50682241c1f1885d05ca23a425a859f0fca0ef434243e3818a0d040738f09077b17ec04c888685cb03140e384a306760cfc04d8db90dda1bac3b28775077a108c2c081011c8a221a13dc063084a0f8c13d83e705ca0b2c228cf2f113509ee06281c709460cec19f8935125e12cc63a878d217a045c2c0888711d221746cd809b04f61bb2172c0c5038e128c09d8341067a0f9c48984b904363cbc313889b20d6091c08d878505ca1cbc15143e7838e03141a0833d04121e3448788831b361b9c1f3821a87c7018c0e38905120e240c47d821b0b1606c431385b511da16941f183f311b5109609f8907126a24bc105cc7508da082c2cc858d07db190431b802280c7018c06242bb83c604820e3c1c711620aec4938671018a04ec19d8341067e1a7c490891b07da2384256873b0dce1d843b8842510fa3914784858110aa112604d83bc884b0314256844910aa045c07384b30bf6109447e4449818a12b419d833f013613641de88fd088b160463a43ed8576249c458891b0d3e24840e38671018a04ec1a0833f217a12d42cf88fd0fca1a14254887d0bf61cec1f641c78576071c49343ed8ee2109215dc8b107da24840628f2f0436224431a863b063e1114470891b1c9206c402988690bee391442a887d04860aea222c3ed12423cbc448858b0436111447e80c5096a16943f2818910fa15d484a812e80bb017481d444587da2484104891a888716fc1a943ed91e20cd426486971ef6189c31e85b512160314257866f02760d0419e833f097e1cf422186bf02263a3c1f64443818a))) (q (q (ReplayFast.packedGroup 6 0x107a24aca311b72257222fc5b5045111661f98bdc840b0fcc5bc40379ce60542013c027006e34e422c86a10d46268c5e98bd1060a082c5df8331019207e47db8b3b0226081222cc0371a72009c4c38b710a122dd42518489041612f45258b6b034e11163748797084e132a21cc6d915b50ed61fa8bb885671b640d38aee82ab142c4a44027804e055401b8d39043b0fcc1da86a117d1055601b802707e60cc40648fb7023e048c0aa849703f208741058113092a109c3508303168626b41028bd6843b125452686a114cd055624a8445069d016e09f84a0804f00dc19880c91f6e048c08f805b1a721284013854f043a0acc5cd815517d10ace35084bd132205f45c240279ede009c18c8f510565064e22f84590cc1062e0c58a590d462a020c5c6a10d3a295a02dc037066203247db811303f2125402d818b08720c0c35181930aae12ec5a189ad0596082c3818bd68aaf125424f85571306082c4da84cb0f321b8c22989751eea39144a085598342014a0c9c49f17d6272425d819288732e0414d89951b6e05f42c08585171231d45ce418b892a127c35084bd031610e44bb89890416262c26587970f321d8c371845312d239142c083b7069a2612229c2c908a510e625e8556831712f4350849f032614f202dc33101923edc091811f03f2125424f805b08721a8c0c58a671502082c25d818683171a8c24a81dd0316009c7e68beb13923d1c25d8157163d10e624a8a59053626540ee8027092e3f347a381570a05016e19880c91f6e048c08f811303f2125424f86a1097a1a7421c894714ae055c2658a350f2e1e647ba8e450dd21b8c2cc815100b510e634e86a103ba009c24b8fcd046e14f45948f47031e0c9c2818d9b0592093c7bb86e682ef05dc0e9429b897612f45c0421d8cea131c204846d0966185424c829b08723d9428e85770b6106062a38fb7023e048c0c0405b855e0c5c19880c91f6e006c6ca82f7087a016c082821c83030c647a8818080b7044c157805b01720b1409a4497804e125a2abc49f0325153e53f86a114a9152e29e86a3139106862e281a08a93101c265454186062a0229ec9930d3a265229ccdb914b23e64536418794b2061c4a945378db236e451f45338a42132a298c6d91b722902297cdb907ee42fa0fecdb9013607f2296c3110b0a19bc6dc809b0dce1bb43d785070e1e1ac2294c085039d14861f98bea8a171b6451b44ef8b3a1bd2228c08501c50fae4ab8db9145906ee4bf8db9148d060601384510422083c0f081bb0302008a1c1c38308c1081616587028033147c00c41ad840a06b2141c3f307d50996185826484f30a0c13c437d864e0df2250c5011f650c36180830c892f0c6425044899e120942233c1dd01b9081e0de820686fb046c1be443584860ac215cc31f057100de2338037086a1a8424483f5027e2ee2244c13f1745119e01b843507ee0fcc350813f174d111635086a3027e2faa21ac037084f106c5b483f516b5106e1fb83f316b9101e1f9834e880b36e452643ff96e20ed61f98b7c86bf2cac34e8b28869f2e0434e8b7e827303dc09c42dd859600b20bec49f02f90abe6dc86d9146905ee859897680b736e407e8a4e806f00dc02d86a10d4605ec09f8aca82f700dc35186a100b60c8409f8bd317d6127c25d817b1502090c4e48e5105620b2c125417b8d421a8c4e484cb0d461a840bd8b1f0f2e1ba48558f9901262ff430e8a2b05ae144a125cb1f04fe2d6202dc037027e1a8402d8ab1156a2b2424f84bb04162ae426587970dd23e644b2405b806e1a8409f805b17722f4425d820b177e125c26587970dd23e644d1405b806e04fc02d41e98996142c3d0405b893e1a840c5805b064226b4533824307c20ac42c08e451605016e24f832109760554105805b12a6132c18182430f421b0c19c82cb059a260c13f897480b712ec24f8321030e36dc121809b0b020ac402d8e451615061e0c38a6c82ab12ec24f89c714fe0554044418b8d4204cc23c84bb135a2fa424580e71e122f5c2fd8099160504ce24f848b0112039c78485fb09961e5c374877303160c14099418b936a25d44cc80ff20b904ce36c84ee8113271c0c38bfa8097062c5524037806e012c5bf813f0d3a2e02025c037213607a402581330976131c09f8089081211b4125869d132a019c52c424b873a264c5ce8a571b721b9c3f58767012d022625d84cb0f2e1ba427c80890d3a264a0f4caa5027e062e34e8aa6809700dc0258133827e142205acb650d3a2d9a050cb890d3a2e1a025c39d0976426c26384cb0f2a1fac3b3813f009610242368097173a265425d909b09961e5c3b186e902f6140c30e8e291e7a024c07b843f06960edc2c08381041d025e19485b90d220fa431387dc8097426c09f84bb09961e6437187970dd21e543b387eb073a07a426384f9065216e434883eb07d21a7431380b1016602d41b488bb13262e1c0fc817b1b2e03f402d85030802101c04b846b0836044c091871516ca012c0508133069a0e3c7b8854104963afa050cb8701fa04d409982c500fe1f1c4fe4089a15e36e47ca8a4e806f00dc4c38b69094612ec044820b16d6132c0bd879715b61ba478481a7149502265b88037893e00dc54e895909762a8c1058a9f00b605ec04d8a831e1228ba01bc13f093e131c01b820b0112262c4c489950976) (ReplayFast.packedGroup 6 0x4ce09983f307ee05fc01a4133804e00d4033813309721a8424f84cb0f2e1ba43b1816f02fa04e43c68e450a7226d42c08191076d04e601a86a1004e019c099849f0972132c3cb86e902de1e84361818702fa14c44ba82cd0662127c25c84cb0f321b8c3cb87730ec6032409c89b5080603fc20f8191869a266209cc49f096631d430a8dc50b0216641768791076e08f41a880930696176420580e3027211020c3c49f03221e342128539030e260c05989648323127c2988975097a06444a9417d935a36e4533416f804e00d40338133097205ba099c6a10a161a844de813314ea2f7c25d8db702fa160463a8bf082671a844de80e70266137478485fb08f22fc404c8b1283230b3404a417f8d422e9a0b7c6a1026502ce165809586060c840fa4067806a1a8c24f802700ce162c10d8e490b6a189c0cb84b91e5e06c404a804f016625444b189ab1302090c19083f3059607a2059c4b9093e02cc26583f31566299427982dd168102ce3cb86e9052e36e429b80f71b42274a04ac5650972127c2ce8031099602543ca87a112c626ac4c087670e4e1b0c190839d07d20a0c165811b0af20dbc05982a302de0b6a04ac3050972127c26581570f2a1e5c3d087670e4e1ba43618297215603dc04980950322186c0bf83150425064656b8a8916020b2c18f811b0af20a0c19c819102dd065e72489bb157e3cbc22c8321169a0b2c0cb802d14e5065e5ee84bb137615cc0ab8b1080cf1a8c350849f1812152c25c80670316065c6dc4079859a01e2033c6a10a9612e4351849f00ce2ff47cc81978dd21e5c299417b85960432033c6a30d42148425c86a30d42127c26581570f2e2c7c374861d052e03dc0408a2a806b00d4033849f004e26445c68a55097205ea01ac28f0632019c0138991171a12e401a8335054a2b941ff8156806b12e409d849f173637143388b85080603f41d687970996065c01a83b107560ad2147c067093e009c09584b913220a3c52a817b9b721ba43cb817a851f019c250821b0c4e009c0958f2f13222c9c08d828f09f62e14373877b1b990a3e2508f2f164e04ac5cc811b051e2b9425c849f0c3a05ec3cb86e91e7a03dc157c08105090a26373811b04bb1dec7a141978dce065c37542319b6e2f6a0bdc3ff099504ae1a08b8e811f127c26587970dd2055c6dc8a3c811703ec11840678116019c10d86270b1616fc724849f004e3cbc1788475011e12e409583f309961e543cb87270dd20abc0bd89690236158a095ca9d13122b741ec8b22811f2de425d828880cf022c2c585bf004e3cbc10d807501de044c0c485651c9210bc313849f0a92019c25c808f04ba132c1f98a9d13122dfc526812b01360c3c2c281d70dda1c3c0ff89f302c60b5c0e6425d8f2a1e5c3bd86e9089e04ac1b58a491b722612095c405131103be10d858b0b7e06242b28e491e5e10bc05f80d901aa179c28f851d039e109c268408f9e5e162c2df8e4904360cd433b80270636023c00e825d0ead023e10d858b0b7e06242b28e491e5e10bc19a8677017e036404780d50bce0bf428f80ef039e0b64213812a80cf26345bc8a5100ce2e3a2a4cf2f1c9215cc21385490972132c3ca87970e4e1dec374856d0ab915264c68b7915c212ec0ab44d5862616140eb81fc87b3046c26a41ab8886171c65981ab090a16641ec85de88fb046c3178f42840b075c23e408b8116009c6c38549040a1624722878d084a16042c741978eea065a2c7c49f0b1e26544c589770c5e046c7a186bd0f32165a2c7c58f14b236dc5c0458f893e19c42c7877d0f2e132c1f985a71b721b9c3758775032e2dda2d3ca43149e18bc08d8dcc8b1f1ba41d68db9149d162610280270116361c24f8589132a25a42c7897706fa1cb43bb85978b2e132a2c7c58f0b2f0fcc4c4458f893e132c3ca8767127200444ac898513120dac1ce85b907d1162624f8445055d161e2b582d50bca179c0668599020e198c306821f1a750816013808b131a29446dc86e90f2e361c102849f099515266c3849f031614f404d830f028e1ba43cb8548832f04ec0cb4425862e185c72282d304a616642c68e91020e10922adc1070cc5114e08d837d1e62114a27cc56b083711bc3354407a116179a045c49f004e022c073848b1e1217ec6c382890836132c3cb86e909ca127c2038969075a2b7a203c7730dd2366c2ad4289931a2b8420d815684f31804844408b84f2009c2c18d870a7a161c574849f0116101c29e8b9d09961e5c3748f3d01ee0204015408b8a7a17ec30e80a109f2100c0454279804e160c6c3853d093e152434e858715ce1e543cb87eb075a028430e81df16523f842da8025154a16e41a741df862a0cb416982530f4a400c1448ea11d3a09e408381de8b0f101c0ab458386762e3a2bfc11b04910a3e164828e8af30b2c08743eb9c923cbc1f545778c1a1a4c2e180228ae706c42ce85650bce037c27743bd82360ef21fcc3f912de03fc4d7457187e626a2152c3150cee185c72285f70b2a0a922b6c11b0972086c313844f0ac62b741b58ad88ac7366c1b0832512b115765668d9b12ed156e844898a8aaf269436c8afa8a170fcc5ef44bd9516366c4b2449785ee0bb414541df83be0dc215dce6505a615e479b8e8a80230b540ce83dd0022037415d9038875b1dcc374849f080603f401a8d97075a)) (q (ReplayFast.packedGroup 6 0x79a13dc4b50436169434285930311065e0cb86de8457069c6dc8bba83f728346dc893c80bf017c5e48a77045609ec14184b503f62d3c16589bf0662032460683230ce2093c05983b317e616946e28c7505da0d447a8801a850709ec11580dd144102ce18f8303067202cc3a1427b80be2f2403c822b84562d3c53b8ac1067e0c84181805f179212d413d89bf012a1d0c37480b3034e0a0a13dc2c703f508ae53b8ac1067e017c5e484b5065a3cbc5f089bf0276303426185b90ce2075c190830304f61d043f587110d2208ac313818f0a0e09348418a2084f7019c0fdc7e5162902ce09d80b281bb03240ce80dd036a08a40f28f5283ef0c5c13040b381f6093c05941c386462b12059c7210dd205140a0826f04e211dc0fb81ef03f501e619985a500f2070c17580b3037e0bd401140b38c1a3eba03cc4e90b9611a202fc3a714ee0c0c4df8db901361b9c37686e90e4e1c3c3a180b3181a19c41918079169e0b2c04a8a21158203241988133162a185c3f28e4505ae121402f827b02a616c408990050a3504ce09d830301f60aba03cca77137e0e9c33a8079162a0c5c09940799b721ba43a186eb0dc60b3404a8a2115820b540649039022601e2059cdb90dd21d0c376870f0dce1c9c04d83031e5e02cc10d8b4f05722ffc31382cb02360a8c1b08b151442185c16b827a8167192c69c8b4f01662b0214ec971136e0a744be433f848629da171cfe10ed2063216ec77504d90b6e7248b5284f70934171831704f61a1a15dc5b500350ad672489c284bb0e7412e42b388060f92157c4ad013642dc37587230d820b1c127826f20623942147c33308ae12145d486970b9211d2141cbf30f1a2c5213bca530136263a12ec4bf196d0906252839d07e20ee20c6c4bf073a0fc40c6403d82761364201803c844b075c296421d8aca16742f342138c2206ca0face970856396a0c8c19106f507a604d8fa71b71016619082c7049e016404a413d895a026c09e8e50838f162c10d861f0482071a0c8c545205a08ec0638f7e82fb151480c823a82df159401140ef806a00c401380891786267c2518f2f01de0cd410d862702de0c1459b811b059608743818af50f1a2ef20b7c4a31642046c10e8adb0f1a0a945b58a4b1b9a40040d340ef89a62dc2044c0350062009c044899b130e1a8c4d082f106a605f412d896b12b625244bc8243023610dc10d4089806a00c401380ef02de0bc410d86271c92128c104817d036202242b285990dce1dec09c81130322373410e8aee83232db45998aad15e2297412183a882df3cbc01a40ef804e00d410d80751c92128c01881e91e5e06c4109821d03ea097407786a3142103be01884a3004e07a401a8f2f043601d4109821d03ea03bc112816f032109762b282d702f23ce2112c0310946009c0f480351e5e086c03a8213043a07d40d8858b0b7e392426483350cee1524077801d03ce0e940c8827706b213da10ec6d90dd61b8c0dd80791641084e7978113023603bc3518b3883eb2bdc3518ada83d32f143518b6c83770b24045c08b0db1065e23986c4832b39242178e96832306c46d089f0830f143c1124035806200d45e8803500621a845b841338c2e0aec7224035806200d409984a30d42268a099c0350062009c35086a3178e268c5e9830502662be4784878d084a2efc0bd8b3a82670b346cd86eb0dd21b8c3ba874300f2046c59d813314c202545588011142504ce07384dd0bf642245df4035806200d404784b9006204cc2848b75130e3c243c6842514962dac59081a7023618bc12e86e682df0f2c7da4133811e12e4018850916ea261c56d815715b604cc373872706fa2c841f78187063205ba0c3cadb02661b9c393837d16421bac3ba8dc516d642242fd80e702df161c4f8415583c6007a099c439130d023e018802716d902261598154806b128c4c34031804e00d401880890d460cd42c5821b0c4e04cc25c808f1e5e05bc3c682a51c8a416c2ba81890a3e06440dd81870596046c4d98f430f0a1b943978137021e01fc0c781cf127d064625c849f0dce1ba43bd879709960fcc5ea8b3f02363d0a0c3cf991b7229aa0b7cf2f09721a8c24f89c516aa046c0b784cb07e62f9a0b7c30505961c0c5fc861d0f2e1ba414b8db901ee0abc53e408f8972086c313849f1e5e05bc047897312fe046c3a5872d0eee15c4265408f9e5e023c1fb8b2c82ff2b5454b8435148d023e18284b902ae023c56a848b0596046c3818b0882df271458d8b55063e15fa099c027006a00c4044821b0c4e162c2da83350d4630144dc8f2f060a2d2c15c82cb02661e341528e4517de416c2ba81730b6201fc50e82d71cc504ce4dc849f067e2c3c37382490ece044c05f80b105062f6a044c44909721284350849f138e04cc58e878d043a0222099c4b9043a055a033c2cd06020ce2018c13300ce00d424f802704b60bc41a9820902de12e40be821b0362189c2b2859902fe061c01884ca830f1e543cb87a10e4e1ba4361818703222554059896683230b3404a89ed07d5061e4a189ed128905fe24f80310996055c3cb86e921563e640ca417d8886045c07385f708ea12142bb416f85e208241a9825b08860fe4248821b036211d42b28599093e05bc2ab8297092a12ec4a580950d860fcc3d084ca82df1bac3718135022604e605f80d90bcd) (ReplayFast.packedGroup 6 0x19443558e0b1c223d9c29584ff0f5a155202fc053005a039c2fd84dd014625c45798b0715d63e6407e805e814700b402984dd018a042c07382cd20ae02cc01684dd20ae0b3418085a101ce045c24d84850bf60cb436c86eb0e4609cc0b1820f0146029c068812102a502ce4ce89b1132e0d34704865d1bf9017e1a682dd0dd5014e5c980530d1a00b458a8ac1137e0b3407d848b0216288416a85d117c216e470140539e5e3032017c0230286425a016c05f005a0c5c767802f005a0c5c02f8a530c2e391421282f11b8a16342cc8a45129a29ec5348f990dce1dec08a8a6f1eea0fb4029855f0cc60b5c4e7402f8166017c01683171b8a1094722802f16de2cd45dd899d1f320b2c37386e90ef61d0c08a809517822abc7ba80c90ab22832017c0b300be00b43f284851c8a160418b8dc501ca00bc5c183e1156e02e450b402f81360c3c0178327005a1f9424d80fd02921b9c3bd8115061e017c01687e5090a121c72285990b1a185c08c8f7507da014c2af8663058a0b5c381811308d6429410189f91ca208a406b411980be00b43f284851c8a160418b8dc517160f8455d8a1b0173032419882d70342054c05c825700a50456260847c81cb00bc4c7805f005a0c5c6e289b1016639142cc858d0c2e03944db8f7507da014c2af866305ae24f2072c2cb098218bc08d8f430f0a1af4361872f0fe202547968fe112be063c22f402f80be00b418b8dc5084a2c945a2897d005e3e62059c05f005a1f9424d8e450b020c5c6e282f1084a2f345fb8b531386026c18780fd02921bb43878b971a6e0b2c56280c906621c0c089811b1f6e300a031c4b50b3e1a143068ecf05d2169422181891f3a008a02ac17d1ef900f618781fc805f026c3768765167a0904597402d805a017c01e8a53147629144a6831f005e082c10490bd14de29ec52f862f02360152017c03d14762534529813b005a2914127831f059a0c0453484a9201e1b9c39380b314f619c4229850714de075401780c9066208dc7f78fb6805f28ec180894d201e1b9c09d831f049e19c42838727059a12a4158812f0bfe180c80688511466076c0ec8219053e0a8408a81190c5a018c211802f02e502ce09f821b14de189c2bf403d805a017c01e8ae315a625c4059820b041242f46e28c75161a2c6457982ed0b0236e41f086e7150a1fac15d8fe081670b2c1818b07034e1ba43a18095150a032419880b31f6e044c38140b3960e0434586403d8166263c0168b2500be00f41058209217a2e2c5cb8b6f0c5e046c1938055895a092201ec05f0166263c07d813b005a2c9412782c9061219f40858b83201e40346ab86e702ca17ec4fc856b01ca00f45cb83270766141c6fc81d703de1aac5508d890ffa032406f80db0d9e36ec6fb80551a8100f609f827b16f62e2c5b784bf007903963388c77172e07cc0d88599191902ce016805f059a03941058209217a371463a8615209a0bac17482ed0b3204f41278167027603ec05982430266032411b8351031e1ccc31390990e521ba483781aa826704ec8268ac50ce204ca0b3c9b7138618bc7f1829d0b6a090c00d895e827b41344be8b4916a62cd426086711b7204f437380c900361fac1a885b51e821cca072c05f005a0b34184867d0216415c0fd831f049e039409d80b30486070c1a981e9019208ac37386ed0dd61d94391826f02ca07ac0f981f10a0e30ec338847f18b6036c5fb86a5179a306c3fe82c10d9e059a0e1c309156e40341d981f30ce2323456285990361039602f802d03f6093c18f905702160b3418489b104b6257c0f480c906620ad44ce8671094a039416c856b08a626dc7db8113038607b4390876303560b9c1378481191231642fd81f303e2064c1dd83fb190107b6370813483870c7c16683391f921d12072c2cd0216415c1848c791bea24f42b581c303e207b4072425b8612075c121809504c61d0a0fdd057059a25f45a2900f0dd61ba43718743012a2a540f480c906620b6c59a81fb1f6e044c09a41fb8ce22d245ec803d1679070e82b810b1b16037c06d840683570c243908a010d6504ce09e813300b22aba09eca95166a075c121813c80e326744d383f1132d00b60e1805f00e206ac0168a7b0ce228ec4a6813b01f607a452f84ad052e1b9c06481f903f629bc534825d14c507a625a859f07fa16941aa8684805b00b44f1805f005a01c40d580c903f207ec512893d142a19c45ec81e883f70cac63a8dc50b1a16641e382ed020e406c1a841e99436285c01e8403141a026425a859f212901c603881c3805a27e2038c02d139e00b403880d700be096c0fd828303d2070a141c4b50b3e0ff485e86850bce042c82b865b1be907ee58c8a8512e20c8c04a8e510e862bcc37490bd034e2c1a0e1c067012a070a0f4c7430dd207ea06bc24313b501c616689e2805b017c016819d05aa15ac1ee858703a234ec0e68e6d01ae19ac63a834908dd00b6141805f005a0b142b5858707fa038406c81d302c607e40f48a531542263c5bd8b6f16c22e2c2dc8db900e206320f4cf0d059a28ec542897115e6075c12181e8805b0a0c02f82d50ad6161c1fe80e103a607443a79019016e2d8452d899715522a6c0168b9e832f03ec09a819701150a0e02f825b172e2b1453d8b190642090c166858707fa2f3472889c280bf017c5c941e7803a)))) (q (q (ReplayFast.packedGroup 6 0x392401a818107fa07b416b81a11f560a44020837b0cf204a20f6c1f10f1a097c02781fb026902d605a86a30d422eda09ac25f009e03240f8878d0c3a0cc402d810b0a0203bc0f6858b1d0206fc3c685010436011c09a810b00b607cc16b8da11c42398a0f9c78d050107c6077825f009e07c41fe81f303ee07f416b84f883fb097c02781f101a607ee724802a8313123c24280a9031107de30d861102a204f20f9c3fd01923dd40ed813d015217140718041026507c606980c90662042c050805b017e162c74081bf07963ed46d08284833f152c350853c83070d3c35186a117d5041608281832139061625890c3092607c41e8412982521d440c2807d8106067c03e4129819206842b580110c3a0cc40d48129046e01dc093840d02060ff414681b901c6053c1e141298c3a0bb4094828b2036388420b81d083e3102c02041ef8b7a10cc14641ed89620d7408283cb1ffa11020c2c185003d0606236818103b507ae1a180e283c30e3478941db81920cc47db8123023e10f40c2c021030905de042817683b308ec11b853b01f107268518e86806f0cc40ee8e57062a00dc0124043808608020aac1551f99071e0f2823c82530bdc09480f883870c3c2518144836b0b4481c41a985ee11ea0d3c1dd062a372a0c4c0e3008a0f4a0c2c1e301790606204843a82ff138c26f864c82f71db42f34165a046198a09ec5e30bca157c020405196fa0fd45b1404f809e0144551819d00a2013c5418aa7006a034c34e8aa4818b00c457a405180a2013c572804f00a203140188ada818b0624028804f15ca0144027803507fa140c2cf8fab13c10206322904280bb07341e08e6c80a3014402780ef00ba15cc040405d9e5e017407784c9066a067402d89910256162c10d8e81018a189c31d87db027a12c46ce8401173212e42518b270236112c3be86bd0dd21e6471484cb01260fbc05c413d89722c9c27d8289170904d605f8751018104ce0708ffe825305e483041198b722df2050c501096a04d2028c04f00a200d4069853c80a3013c099834f0976140401a83fd0302062c857811906521a742dc805107ea2d92028c69d094601440948b8e80a31a7425184cb0f2a1e5c3f586e90d223f840d390b7028a189c59480a1012603dc19682d31f36187429a866306e2014414641198a020ff408c83f516cd04665ce84bb0946046419d8129825206140504129898e04f433d839f0af904665ce84bb0946132c3ca87970f361dec374875f1c9e42dc0a280a1012603dc30e8b6706d614d41a583990736154409489ff089e0b5c7f24111831e08b2031c61d03bd013e0278063150e03bc0c4811880c703bc08c83350642013c0b284b50222098417f806312e6128c11f80071e5e2c3c584817b02fd059608c804f0d46062458d4119806a013c35086a3163a2c7c1fe859f1f56279a027c0ef009e04640d481f702c906a60c48118826b1f94280411981a61a843518aca810302ac18a821b0b16150c231404f826a013c040804f00bb0bc418b86170d0e162c130805c809f03bc027819d01560cd42c5821b1d02150c2678eeb0509013e0ce80ef09920c8402786a300b6042c2c5821b16aa30140d489c50c4e0b2c08d84b902321c0c2008bf9096241f20d5c243129d06a61218a7c833b03bc0c4c3fd036215942cd85e6826b04cc09a850101de060618a85a307fa1c6437d85e703c2157c2ea413d898e187423684e70812131433081231f0a118209ac6a1031604f4350854b0d461a8407782430a020c842518beb026a30240c48bfd1f3203f437586e90eea1d0c3fd83390bf606020c4c4bb09461a8435180ef0a0218740c080950e8e1ddc26583f5176d06061658b5901ca00aa09ac0ef04960b2c04a87430dd23ccc7cc80f7026a2ff20b3c2d702f201b20b2c6a3158d058631c901c82931a843518b1e82871a8c58d413d860e150209ac61d1fa104ce0698034825f12d407741198596046c22587850d861cbc723411787fa168c7d5411587fa02ac2d182b706ed03c60ce832b05aa18fc19781b5196a091484181bf0186031c07885690782007a085cf2f094103a625782b081cb0ff416a856b1f56057c33140d187fa24ea062d03b09be3d5205cc3d51f3e0d6c1ed40b39ae6360c1c38d6a80670bac019402da17235d200dc02d0b56006a051c11506ca3f82040cf09038d006e00d802d01023c245104081803600b430b82d701021dfc2898255014e03a2011c5430045014e1e58ff2803700b40298251005a014c14780a303ba006c064833102c208dc2a38181048e054c24281c8814700b406481a880a700b402980a315c62dbc59282c9049e02cc2d0898f061603ec63a8b8301ce17ec5b08271069a1c9439f826c81672e4c051c02d01462bcc58a85a112e20c142568c75160e039c57580fd1f2a17ec1a68d850dd5028e029802d06320b3405185a109ba3d8c343810b20ae126c2fd80c501661b6437587230eea099459a8b45059e2cba051c0531cee00b405185d1181a2b04338830106322f245a78be1137e12b412784c3073a16e409d80fb0db21b9c375848b0bee141c39d872302162fcc0ea8265082a3e2470740a3863219d419a84c9043611d42ca81e11bf60344108405f888e04d2029c02d0cfa014c2d084dd01ce042c062805f15c62dbc5c18b6120ae0d347048e0d0cb2) (q (ReplayFast.packedGroup 6 0x2c5a122c007163109060038a44847f001c53c4239800e294a118c00714ed08b60038a688457001c50d4211800e278a106c00713b5082e00389ce8413001c4f54205800e288a101c007131d07de00389c283df001c4ce41eb800e25c20f4c0071361072e0038a248387001c50b41ad800e28320d5c0071441067e0038a04833b001c5f14195800e2f820c6c007134d062e0038b3c830f001c5bd4183800e28520b7c0071581055e0038aa08293001c4df4143800e2fca097c007169d04ae0038afc8253001c5d94119800e2e5a088c007179904060038c0e81ff001c56240f9800e2ec2078c007176903be0038aea81d7001c55440dd800e296a069c2d71cb503167038e17070e384a061c59d210102d60038b948163054407c823c81530c142f98f9881430ba43564099800e303c4e18b5316320c745fb408f800e3fea044c0071f7100b601680891e420e4c77f4089872e42b2040c00713f101e60038be480a30e741f4404b8bf607ca01ac2d5024a0202019c1a50c860afa018c2d50ab5009e06a8008800f009c01a8031000e04a48644007806a009c01882cd006603bc2d5854f0d42001c0758d9b0dd21d0c04a8ac90946131c19880c903f2054c03c8b56806b009c025803500a1012e01a8007004e34e40c38ae4806b00cc0038031004e00d44c884a31b361b9c09d85ab0a9e131c0258331019207e40a98b2700f3044c0dd404b8e221fac14d830917362a8c33883290232075c34885070c4e09341278b2703f2049419680b102220b0a018c13f000f00cc0138007089200c458781871c8a034c06189b90b022f0c1188a708063001c01384490066012c0188bc300f216ac55e8a710642090c03387430dd20cf2025c007004e2e32019c027000e016c09586a31809009e0ce8033004e07a401a4027804e1a8c350819d030604a425d8149016a0fd40ab89c8804f00cc003804b006606740038583004e0ff406281db019202a4228404f8702354a025c1e9011d00ce0ce8089004e0ff401986a10d46012c565859f1f56277a025c04f00660c8435081870112009c06883fd033a012c2cf8fab0132250425182b08133090c4ea404b8642062c04c819e806702240258187004e03441fe80a11d9e072c2c382eb0c8a04940d780330cba06b2050c0890096061c01380d107fa067405080c5833a00aa050c56b05aa3eac2f2805d0a8e1442025c089004e0674050804f00962a3410581cb049e0b2454f909312b102860ce8195030e022401380d107fa013c050820b1d9e167c0e582ff1f5617ec062867113d2127406e818d1b821bac391826481bb093c24e898b128e03fc1648204818b2cac4a08b890592423a050c35f0316067c186824f03ae04ec6cd86e70a0e19c43378b9c8133128c21a4089800e02241fe819d0132167c7d580a10d42287a050c00713ed026619d82e480a3028401a400781320314075812901e2040400380510d422d5c06e8a2880a30264094805081e3432457240eb938e1a844c840c581d6001c04c812901e201e406240f182862b92075c007025e03ac0038099020205bc078828482df2c9c3518b54825f01e407740eb800e0264077807901d504062518200800f061c080809902de1a840d584a3000e00d456490c90b560c8421a854e800f3cbc097800701dd04be027821b0b1618ec0e182670bf640ec09786848387128c1008b468357061c4b089c712e60c8407785ab0356019c3a087271e5e086c4bf862713d905be0c3809900a312e4572899100a2055a080c09901d6128c0c38101163608040858b548203128c3518ae50402042c59340eb93221a8c4e240e78082178c2f385bf02dd026609482030386039c3508203033a02641fe80ee813307ac25c80eb096a167c0f486850bf6040404c8b0b17ae0fd40ab41eb81de0ff40f54101975a099c57640eb83ee12e4075810107ee0ed2080cba307e62e9a075c4a309961e5c3748f3309ae03ac57c8101148103ae07581ef14d907ae2cf8fab1281039e10180e7038742f4077418d81fe148a080c4a30a5d039e10180e7096a167c34283fd03d23eac49c85fb13ea02662018099009d039e24e8203033a12e40f581010912039c2fd842709961e543cb87670dd21dcc27284e1038608245bb85b903190826201900f083a0d3456d418d96ee06345b541018972111408041eb893a067425c8987131626544c283f709961e543b3877b03d626220fbc48903ed080e0ce8129040605260a48502840712e40ce819f02ae02d41fa818281ff03ec07f898a8403046c0dd407580ea086a0fec63b1f3907ae201818d06d61a3c83540a181422b92068c3fd0b463eac08a402581920cc41fe802503ba02ac1bb80d108ce17140f5823683f708740d841f786323c242d0823901ce17dc7d585e709d608342af84f4832b13345538325165503462d1837701a202ac3e140c79e5e065203ec0c700f904ce01f813283e712a47c540d1822a03420d3c4a704f104163118104814f029c0d341f1809e2a120c3c25f009d00c61d38030812f130c04b416d8a1e05b201cc039030d070e027900f153d04060808a4f201e28d2080cdb903862dac0808ada83df1ba46dc86a1177d06ae0d5896083db15a473141819b86177a09ac43103dd030e19982a4814b078c06183a1014a0242094c25f009e07c430e80c9026a) (ReplayFast.packedGroup 6 0xfe01f856f0a9a151c0cd85e501f1029e34f8128807f039c15681bd007e131c12c403f855a01dc0de8f9106ae039c83c904f06da081c2b7848705b2021c01f8045014e0f4c00d8dc30263178402d40e7a05a04c4073805b0ade0ab403b8135036e17947338514826b01dc7c886991d86272a073c135055a039c0274131855a04c209ac56f055a066c098c1bd0469045e0d080b0821f403c3f383e6821709dc13c40e786a209ca059c307062208e2050c0a104a20c140f540a186020c2c101408b83ba036406f8299014208da027c01b00930aec05a82cb00b60124140811b05fe013c080862f0166022c12340b38576046c17f82cb060a1c0c14d861d02163f8407387f10fee0cc439586c301663cb2085c2bb0c5e130408d82cb0b6a04a408583170b720672085c2bb019208ec0ce818f06d61c2c08740e78576046c1658fe31fc209343f887f70dc61cac3618f2d031e02cc064823705da08142b582d703a20a2c03f81308167063c18b8205012a039a027c2bb05020cd42c5821b1c9210bc2e18627062e081402783bd048e02cc073ce97047d02ce15d831f0596090c728830907fa3a04073404f840a0b2c394872b0dd21d1404a823f1d2e091c07d80d1052d012626380b50576016c17f813f026a0534091814b023e0124027818f040a085c089805b00b201341234059834215ac7ba82d70162186c085404d860a0b2c18f80fb049e0a7c394872b0dd21c843a2814105ce062c0268338809f02d4165831f046e07540f1801f005615ac1ee852905ae058c7fa82468093067408080b505760c5c2dc80b3040a0c5c163856b0286013c024840908ba0a6c1a486610952091c2fd812e809f15ac09d8fad03260d242fd824700b204bc11f84ad022e0c22024c56b009214441fe80e10252013c0e740b39396154c7b8856b0a8e177c2f283fd01c204a40598647081211b41c14135833a040426182c7016a04ec26382bb05960c7c0b78317026a16e42a9827500560a6c7cc80a90dce1bc412187eb047e1a4408b862706120524235416f81920f8a09ac19d02020b1c05a84c705960c7c18b802b0ad6050c0b7829b04ea405c1b4813482df16e4261813b1f3202a437386f104861fac11f8691022e189c18484650293100424141438ad60c14165831f08da0a6c7cc80a902e61bac121807f0e4608fc0e78e9702c6062c12341358202067418b85b90986189c32086910a221fcc1f783fd0d7e0fa41ce8308825f3d64132410b8cc6116c335405b86be042c0978271063e04d400d819700b6086c1418627023605242578248826b092c1b0801b04e20d9414184a1021604bc08d8143049a095c2c58195046206ac118810b025e0a0c08d8197060e0b2c18f821b0c4e011c15181350e5605bc3a280948357042c09782cb063e06fc0b78095061e1d020cac10b025e09c416583650506006c25081430b16046c0ca82f7003606ac721841901563d1a0cac1971d3203dc1a381488287006c250819506663a0414381bf1d3a050a143c01b0b1612820a1c01b0942065410d801b032e09c4183836509420ccc74081bf021604bc1658047026b186c335810b025e0a0c08d8197019201d40a480bf0e060d1c1e5814301ee368407c9009026a02da0cac01b06ca0a0c250810b025e046c14387410ef6086c313819501f212fc368428782de042c09783650506046c0cb8271059602540d582310efe0c540b885fb0c3a0a1c0a180f7094e10843fd43658036016a1b0c24b05ae06aa085c01b02150d7e00d84a086bb0a1425f86d104e507860c384bf09860a1409f811882fb05f426d419b9cbe066c0f08d6e869f0d3c1c8838b1c690d6e1ad835d1e460e14783435d87160e1c77e435b9e223bdc1c88f1c86473c6c78783911de904b671e8ed9025a35ba16dc2cb059a0b6a190c32102ae0ca408c432186460c8407f435985b20c9c05b40fd81fa096a163c6710cde0402130c27904c20b1c1674355811208e20fbc1f705fd0d4e7698edd07223b821a8c69f01e10c3e3938e9b054501a6168806883c30e2c6bc419b872e078203dd00900df0c3c03d806f03350d3e7208e3f070a38e2051c2c10232028c152430f80f60c3c1c983851ae10c3e6b4838d1de1065e00d830e8117065c238808a86930b5c33440b381660d241c783891e090d2678c83951de50d0e32383c885f3006c11f400185f2000414343418592093c30086d68317093c07d905e8257062c164812a867f145c28e85e6852f3cf414b42eb85d63d6a19ec3090d3e044214bc297061107de101869f03ed0cee2b5802a82d3138c07340cb8a0a090c0b480ca800f001c82b4071800e01c206bc00701ad006e003801a84ef001c13b432f800e0f7a195c00720990c9e0038f2a864b001c73b4319800e2d2218bc00715850c3e0038c0a8613001c5e542ff800e270217ac0070d510bc60038bec85cb001c54a42dd800e25f216dc00715a50b3e0038b348587001c59742c1800e2c9215dc00716a10ae60038b52856f001c5d542b5800e2eea157c00716890a960038b82853b001c55b429b800e2fd2148c00717ed0a3e0038bae8513001c4db4285800e2e2a141c00717fd0a060038c0084f7001c6014279800e2dba139c00716c109c60038b9284c7001c51d4261800e2bca12dc007160d09460038ae28497001c58a4247800e))) (q (q (ReplayFast.packedGroup 6 0x3dba022c69f01fd008e335866900461792021c2910d3e0a92020c7eb0e2240d4283403f847209e426a81568073026c2c283ba804717c40114037895a03ac159402d82760892012c2ab068500061778000803b129c25781e880330fc404a401781ae082a00ac203016a09e40c38285054a19bc73d80f91c51004e016809480230e3c04a400f86d60252004c5c50ac2368a002c3310192016c00481f9098e3edc091811f001e0ff4012802103b6038c228804302fa027c0228133012a166c02d8fd505da0bdc07180051eea3f1c13580b102a200fc11d4005864e016c16c801108da001c7008d8b1bfe37f40028dbc8023103c1a9855f0161003e04a80c9001207e40278e7b06623edc091811300b604fc263801b00aa07dc007869f00220164015401185720cac1228099049211b42048518801f0cc4064800903f23edc0278e7b003604fc0fb81130582003c0dd8250801f00240c3827907e20cc4064801b00b63edc09181f9027e07dc007811f006e01647ba810b1faa05540588337020a0a92007c55f0b8a3dbc0c0400980b6392402d801b0282006c02d800907fa064404a80df01c20324198804f001e3dbc01b808b0b6a176c2ec820f07020d640db80b705b604ac130828502320b8c160400f83ee0c4c73d809500221a7c007827b048a080415c4011812a0a1408c81870582042c1b5862f0236051c80080dc801f07dc34f808900f209ec15c811106d60b2c04d802b05ae36ba004c331019200240a9848d017e016c00a80e3002200dc01c85c50026003c00b825501ea040c04381b50ad60b5c237821480270324198800902a6123c00a823300b602fc0088037002612340718191003a003403e8f8d05ee010400c817a8083016c01c85c500823a2c16980488083186c30880b0803b006c00f80850055004e24680390b6a038c1428187002606d42b58fab08a2020c16080a3012a064408d8751026a00746cf401382320a142da80e300260b04317811b1fc21fc435e835c8027170416981c11ed6094c1a282bd02b615942f3801320d20a32008c05b0192002405f801b002202d414281190406094402983c48023016c064801501c601fc00480bf00820044027804d05b61a7c13d82450572046c22a4049811e013a020c0c9001202fc02040158192002405f805b0036013400a804900220812026c01b03ed005602b80c9001202fc06d801500b6085c34f827b039600442b58fab05720b7c08d81cf031e013202bc0c9001202fc00a801b0126016c05a82850232080c1288e2900a71b9c393837d058200440404041803628aa00ac0db066203240048153091a02fc02d801b006e00e42e085c500820054162832703da3eac05880531ee501061698f6b0fa240b40838565067e03c200ac05b007200540274039847a179417b82ed0ad6157c2b280b10c223a2432a81c8802b024c00d85c503ee00e42c082f30f5e17ec0298e8902a2010419f80151cfa03c2029c2f31df613c41e7871301e100e62f380950322159405886111d12143432980a6804f023c040401d814a062400f400b83360252004c12d001201dc09380f3205a0f2c035814f00b60324198800b1ede08f417d81e5003a009c01c856b0bc20a9c6cf4039812a01dc3a9900909be157c071805306c5009e04a81c50862157c0d09009033500760f2809500ee049c07980ed0796007401381c50abe068403d402782d602bc07180730bc9002e04a800900ee049c07980ed205a0cc402d80c9035201ac209814f003617042e2822f1f2207142b5805701b606e401381bd051a017400580c505fa0c6c107815d0bd200e41ba832305b604ac1b5828480bb016c7248077024e03cc07683cb066203240d4801d00ba199c1bf817f06c501760a7842d00ba0194331405d80b6006c064833105fa126418d802501cd015e071819b00ae01bc216808d093100261e5833100b603240d4801d009e01ac0a78229075e17042e282fb03ba025406781c50012402407180af00a615940ec840b20360f34329818480a7066c037843308520f0a004c5c50b8207140ee856b00120744710849700ba179a004c0cf01660b5c02982c50ad617142e081c50b8e0f2c0d4811300363eac73681cf001201fc7a480f3022e3bec32b837f09e1045e2c0856b012a104c80d811700820cfc73d80c506b604dc370832f0bd600e2035c46f00d504b6096805a8287006c0a0c011005501ae02d806b025b00443fa80fd803600aa035c05b019e025406483cb1f6a03f40358087034204a47248fab042a1e7c16b8007018904a62b5805a81fb033c04a819b00b6006c724833a809b013c34f8245009a0ae2078c06f012903be6a9809481d70d3404a40dd889e11e422640a7825a3b741c68d5e812b09cc05380f1012a04fc1474095814e03c402d80951c9203aa04ac01b02520c1c05380f100b63cbc16182cb042e0cd410d858b036210bc0fe86270b7e011c07e80ef049e0ef4394872b0e421dcc3a281a7056e07140cf81410332050c0e780e1043a025406e414382c61494862826e828310bc1bc81d101c2179a07ec0a701e2086c02d81b1008e0cd40fe82171e5e059c0cf40a78036029a07cc25d0dcd031607c80c4800f001c07e81ea81f303e470a83851c1503e61c580f8826b0d3c7208e37070e38ea07cc3911c09039e1d2857b038d) (ReplayFast.packedGroup 6 0xa141ce858500721fe40eb84bf0362089c56787611fbe1adc27e85ed0c11003e1fe8f2f000a01bc0048003002e0044007801305c2090200bc01b00060c6c09f8f2f000a19dc10d858b09920cd42ed85d90b7e036409c81e71bf500461fe82cb00de00147978325002a002473d80030166187400881450dd21d0c19c801705ae15ac331863b02ce06c2008c3fd00de001479783250006002473d80b301ee00440a386e90e860ce400b8da10361004600a861d07fa000c00d813f003a3cbc00280090126086c2c580e1036218ec2ed85d9011201f40328d5503320044765400d86aa007c34f800c803f0444035839d00f100360c3800d04f1004e00082ce801f0004172400d873a01aa004c001009d000e00180fd000603641fe81ad03060e741f7858b043602fc09f85b50c4e044c115800f097e019c1f4400387fa000c2ec80df041e058c775806f0002013c02a8e7b000e037c06181b0800703842c5856b0bbe16442ce80290026006c1fe83ef0012003416a8031005e020c3078002801b15ac2c080d3009e014c02c8e7b01de01bc00d800d01f611b40108042801b39ec037801b000a007a004c06f0ad6177c069801300360ff41f780250702009c11081cf05aa0bac02780531cf60034214843108da195c2fc815d0012007e00f869f048a080413d400d87fa013c73d85df1b3e0034110838100de03640248fe70cc217ec0978058805315ac1628e5b00020152013c175070209f403081d280274064070907f01c24064162856b1d2e0b540e7858b02c6013c1fe801280430c341a0401380de39ec003c053013a0162001c077000603ac19e400381160a6a000cf2f0036001c00180210002004c1aa82430089004e11f8243062d000602d801b004e040400084ed050213040038021062e000c0098321065a006c11f81d706060c2408082c700de04ec6dc8e51007a00ac37382c50b0215ac81f8040804f00840098003000e006c03783550d3e03fc17081108043050c02d4013800e016c00d800102c20ff4015813d1f560b542b580e50b36088c30e8d3a800702040098251000a016c00082930826006c1638007016a0c84001861d01c9000e11c815703ae01bc257813b0166042c13c90b70b0a1b9c37687af0a0e1c3c2f781ff0a1e05b4304800302b21f12009c00700b6006c05a80b3023200042768285098208e41638161065a01bc09d83c50dce1fac00980050642055c0eb8507049a061c2dc86910c4e02041fe813d01ca3eac10f90828027006c05a806f000e08e413c8005064200b40ab400780b6006c000816100c601bc00380130b0216440ae859d0abe008412880b51cf60f1437887e9204217ec01880808043041c037801b010a0b3407d8a2b052e0b5401781a50dd601fc15f86e31cd5004e000805b000e01bc002832100c6006c276801307de00ac2b5801f00ae021407d82970dce1d9c2ef85b5004209ec08884bf001e0142010c0fb052e1bac37186e70ece1fac1668bd90d3e1a44140830900be014200fc2850232094405a8157030e09e425f800f078a16e41ce82a90dcd004e07e8fab00b5001e031816107fa12c42d180ab022a02b41eb80b905aa0484019400180b60004003803500260a94128860100de403c08786eb0b021dd40f9828504da07e403d834b216a01da009c00100de00d400a869f004e0a4412282d5059a180457f808d049a06bc13d4001802a00d4013827f065a00041688f6b0ad611bc0bb902d002603841fe807106ce03ba009c015000a0cb400082d11ed606942b5851080030b4412981a3006a19f41968125023a15ac0bb80c1029e11bc168856b02ee04246d0801f0002037c06d802106ce004a000cda100d20b442b5817704a6280c82980ef01c2000405e83d50052057c3ea8f9a800312dc00083a3020e16cc3338f9b042604c2000c0010822125c0484035803602d414d808f00de3e643758775006a09fc0ef804b050100d600d808f00de005405a829b1f320014123820501a215ac1848037050201ec01a8510806f1bac3ba8036811f0be4037801b053612a40028317002a040419480b504863e6415880a90dd6091c162877504fe0814140856b03e617ec20d408d84ce01ba045c69f05210166122869f04a100761bd87b30a7e060200ac01b027e01bc09d805d011a00740858014803b023410d8005027e01bc797801b009e06c4023858b0b860c9400e8f990dd21d0c047805902ce0c9c00b80a880b30c9402a808b00b1023e7cc86eb0eea069c18e8318811b086c09f81b1008e017403a81fb01c211bc01280ee811707c412182628113059c2778016803b3cbc002813f00de013c00e805d05e20a7415782b502360b840dd81c3045a031c12d4087854a0b040868284810b013412340839ab23b440088ed480fb3ab46a580111d65014e02982c080f703640fc4077854a03ac13c4073802e0202038c5671cc501be0c6801b03ee162c10d813f00ba3cbc2da862705120b7425f811b001e019c0c681ef073a003c03883e880db15ac12f817105ae3a5c03681d30856149c77380cb1cdd00e62558203030e0e7401c406b895a36e41df803880cf1e0406e40659d8e19fc762405d866a016c0d881fd07fa05a202cc06706720c1c123405780f21a7c0ce405585b60b04164825080a71a7c15c404d8d3e0912024c7cb05d2)) (q (ReplayFast.packedGroup 4 0xae2004c007001e004c0e6817900b6000c00440138252003e07e800d8002013c003805b002a01bc18983350006001400d861d03f604fc0fe81b100ba086c03a8047067e059c2f380f1064e01cc05d803f064a0ce43a186e9052e03dc134843e800f016c0018001000a00342b5800f000e004c00a842f066a07f40d88199039e14a47d580cd038a147406a843f1fe602fa009c0070002013c03784af0276016c050866f000a004c0ab82c104a204640979065078a18040eb86e7054a08e43f587670e4e0ddc1be8279050a131c2368409030e0e7400c809680270004027804d000a0c84000804f00de12bc09d80a100aa19bc00d80e90d3e0f1404c82b901fe1b9c127906503761c9c10c811302360a843dc827a800f016c0068007000606c428f8faa801f016c006856b0006179c006800f0002016c2b58003000a0de40d88007039a004621585e4800f0004027806f095e01540b18006801f003402d856b0006000400281d103a6154c078874f0076016c00680031f550036006805b0006006c0fd802a801b0844000804f00de12bc189813b0cde00141058209041a075c8324009819a008a001c06f0012006c1fe800307de0034037813b07fa002473d8003016619bc1f7868d002a0014797813f0826003c0c3823904f2042c16082f502ae) (ReplayFast.packedGroup 3 0x1e0004027800d0016005434f805b0ad6000c2f2805b0ad6001c16b8001000a16d400481f50471002600082c1000a055c006800b002a016c2b5804f00de0c4c09d83210cde075c008800903c20a943488e4f052a0dca008c00100b615ac027806f0fde1ba472780090549002e02d856b000e0b5c000804f00de0c4c00680050642000c00d85e50bce033400485b506f2010c005869f01fe02a4036824306a9002e16b808702e63dd403f81b303a1002602d80030bca001c30e800908da0034000800505ae0592004c00d001203f416b80068013016c0018001000a004c00485530022002a00ac1190596))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26679 : (runProg 6 (evenMask 217) (s26679,get4 s26679 0) p26679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [12] 0 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [12] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [12] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6215 := (m.poolC false [9, 53] [60] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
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
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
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
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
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
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h44 h56 h64 h72 h79 h80 h88 h100 h103 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u80 (R u79 (R u72 Z805 72) 79) 80)
  have u96 := (R u80 (R u79 (R u72 Z811 72) 79) 80)
  have u112 := (R u80 (R u79 (R u72 Z812 72) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s26679 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4139 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1127,(R (R (R Z5374 u20 20) u100 100) u103 103),Z1127,Z1127⟩,⟨Z2083,(R Z5855 u112 112),Z2083,Z2083⟩,⟨Z2965,Z7240,Z2965,Z2965⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R Z4454 u56 56),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1348,Z5508,Z1348,Z1348⟩,⟨(R u45 Z2310 45),Z6197,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3183,Z7533,Z3183,Z3183⟩⟩,⟨⟨Z478,(R Z4658 u56 56),Z478,Z478⟩,⟨(R u29 Z1501 29),(R Z5630 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2524 49),Z6556,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3500,(R Z7749 u44 44),Z3500,Z3500⟩⟩,⟨⟨Z928,(R Z5136 u78 78),Z928,Z928⟩,⟨(R Z1815 u100 100),(R (R Z5731 u96 96) u103 103),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2734,(R Z6867 u44 44),Z2734,Z2734⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4184 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1156,(R (R (R Z5408 u20 20) u56 56) u112 112),Z1156,Z1156⟩,⟨(R Z2159 u44 44),Z5980,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2991,Z7310,Z2991,Z2991⟩⟩,⟨⟨(R Z271 u8 8),(R Z4520 u96 96),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1382,(R (R Z5537 u96 96) u112 112),Z1382,Z1382⟩,⟨(R u45 Z2332 45),Z6264,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3274 64),Z7559,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4703 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1555 29),(R Z5654 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2556 113),Z6624,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3564,(R Z7797 u44 44),Z3564,Z3564⟩⟩,⟨⟨Z969,(R Z5163 u78 78),Z969,Z969⟩,⟨(R u109 Z1906 109),(R (R Z5757 u56 56) u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2775,(R Z6952 u44 44),Z2775,Z2775⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4318,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1200,Z5442,Z1200,Z1200⟩,⟨Z2187,Z6048,Z2187,Z2187⟩,⟨(R u124 Z3033 124),Z7371,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R Z4548 u96 96),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1411,(R (R Z5577 u56 56) u112 112),Z1411,Z1411⟩,⟨(R u45 Z2394 45),Z6412,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3337,(R (R Z7653 u44 44) u88 88),Z3337,Z3337⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z5087 u20 20) u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5685 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2605 113),(R Z6752 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3614⟩,⟨⟨Z1025,(R (R Z5185 u78 78) u112 112),Z1025,Z1025⟩,⟨Z1956,(R Z5802 u112 112),Z1956,Z1956⟩,⟨Z2817,Z7082,Z2817,Z2817⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4378 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1309,Z5480,Z1309,Z1309⟩,⟨Z2236,(R Z6124 u88 88),Z2236,Z2236⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z7509 u88 88),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z4603 u112 112),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u29 Z1476 29),(R Z5602 u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2507 113),(R Z6480 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3433,(R Z7712 u44 44),Z3433,Z3433⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5111 u56 56) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1760 u100 100),(R (R (R Z5712 u96 96) u100 100) u112 112),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2661,Z6833,Z2661,Z2661⟩,Z3671⟩,⟨⟨(R u93 Z1077 93),(R (R Z5341 u20 20) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1984,(R (R (R Z5828 u56 56) u103 103) u112 112),Z1984,Z1984⟩,⟨(R Z2889 u88 88),Z7180,(R Z2889 u88 88),(R Z2889 u88 88)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4152 u78 78) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1140,(R (R Z5380 u20 20) u100 100),Z1140,Z1140⟩,⟨(R u109 Z2110 109),Z5862,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2970 u60 60),(R Z7250 u44 44),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z4468,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1355,Z5519,Z1355,Z1355⟩,⟨(R u109 Z2315 109),Z6209,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3207 u128 128),Z7537,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4672,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u29 Z1505 29),(R Z5634 u56 56),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2528 49),(R Z6576 u44 44),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3506,Z7761,Z3506,Z3506⟩⟩,⟨⟨Z932,(R (R (R Z5140 u78 78) u96 96) u103 103),Z932,Z932⟩,⟨Z1822,(R Z5737 u96 96),Z1822,Z1822⟩,⟨(R Z2757 u56 56),(R Z6905 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3735⟩⟩,⟨⟨⟨Z35,(R Z4254 u20 20),Z35,Z35⟩,⟨Z1167,(R (R Z5414 u20 20) u56 56),Z1167,Z1167⟩,⟨Z2164,Z5996,Z2164,Z2164⟩,⟨Z3011,Z7314,Z3011,Z3011⟩⟩,⟨⟨(R u72 Z286 72),(R Z4528 u96 96),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1388,(R (R Z5546 u100 100) u112 112),Z1388,Z1388⟩,⟨(R u45 Z2336 45),Z6280,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 (R (R Z3289 u56 56) u60 60) 64),(R Z7598 u44 44),(R u64 (R (R Z3289 u56 56) u60 60) 64),(R u64 (R (R Z3289 u56 56) u60 60) 64)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4708 u112 112),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1568 29),(R Z5661 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2576 49),(R Z6648 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3574,Z7813,Z3574,Z3574⟩⟩,⟨⟨Z979,(R (R (R Z5168 u56 56) u78 78) u103 103),Z979,Z979⟩,⟨Z1925,(R Z5768 u100 100),Z1925,Z1925⟩,⟨Z2779,(R Z6971 u88 88),Z2779,Z2779⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4328 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R Z5454 u96 96) u100 100),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R Z2210 u44 44),Z6064,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3043,Z7491,Z3043,Z3043⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R Z4556 u100 100),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u12 Z1416 12),(R Z5583 u56 56),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6428,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3352,(R (R Z7660 u44 44) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z696,(R Z5093 u78 78),Z696,Z696⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5693 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2615 113),(R Z6799 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3619⟩,⟨⟨Z1035,(R Z5192 u78 78),Z1035,Z1035⟩,⟨Z1963,(R (R Z5807 u56 56) u112 112),Z1963,Z1963⟩,⟨Z2828,Z7086,Z2828,Z2828⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4403 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1322,(R Z5489 u112 112),Z1322,Z1322⟩,⟨Z2240,Z6140,Z2240,Z2240⟩,⟨(R (R u124 Z3103 124) u128 128),Z7514,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u1 Z414 1),Z4619,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1484 93),(R Z5607 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2511 113),Z6500,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3452,Z7720,Z3452,Z3452⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z5116 u78 78) u96 96),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1765,(R (R Z5717 u96 96) u103 103),Z1765,Z1765⟩,⟨(R u124 Z2669 124),Z6842,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3684⟩,⟨⟨Z1095,(R (R Z5352 u20 20) u96 96),Z1095,Z1095⟩,⟨Z1998,(R (R Z5834 u56 56) u103 103),Z1998,Z1998⟩,⟨Z2893,Z7205,Z2893,Z2893⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4163 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1145 u88 88),(R Z5388 u20 20),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2133,(R Z5871 u56 56),Z2133,Z2133⟩,⟨(R u124 Z2976 124),Z7255,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z244 u77 77),(R Z4495 u112 112),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1359,(R Z5524 u103 103),Z1359,Z1359⟩,⟨(R u109 Z2320 109),Z6220,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3237,Z7542,Z3237,Z3237⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4680 u56 56),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 Z1509 29),Z5641,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2532 49),Z6588,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3536,Z7774,Z3536,Z3536⟩⟩,⟨⟨Z954,(R (R (R Z5144 u56 56) u78 78) u96 96),Z954,Z954⟩,⟨Z1830,(R Z5742 u96 96),Z1830,Z1830⟩,⟨Z2764,Z6911,Z2764,Z2764⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4270 u20 20) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1190,Z5425,Z1190,Z1190⟩,⟨Z2176,Z6012,Z2176,Z2176⟩,⟨(R Z3021 u60 60),(R Z7341 u88 88),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z300,(R (R Z4535 u96 96) u112 112),Z300,Z300⟩,⟨Z1396,Z5558,Z1396,Z1396⟩,⟨(R u109 Z2360 109),Z6365,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3320,(R (R Z7636 u44 44) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4720 u56 56),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5671 u100 100),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2587 49),Z6668,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3581,Z7846,Z3581,Z3581⟩⟩,⟨⟨Z985,(R (R Z5173 u78 78) u112 112),Z985,Z985⟩,⟨Z1937,(R (R (R Z5779 u56 56) u100 100) u112 112),Z1937,Z1937⟩,⟨Z2783,Z6987,Z2783,Z2783⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4349 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1278,(R Z5458 u96 96),Z1278,Z1278⟩,⟨Z2215,Z6084,Z2215,Z2215⟩,⟨(R u124 Z3081 124),Z7495,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4570 u100 100) u112 112),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1441,Z5592,Z1441,Z1441⟩,⟨(R u49 Z2492 49),Z6444,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3373,Z7688,Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z5100 u78 78),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨Z1733,(R Z5700 u112 112),Z1733,Z1733⟩,⟨Z2628,(R (R Z6822 u44 44) u88 88),Z2628,Z2628⟩,Z3635⟩,⟨⟨(R Z1040 u88 88),(R (R Z5323 u20 20) u56 56),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1971,(R Z5813 u56 56),Z1971,Z1971⟩,⟨(R Z2837 u103 103),Z7090,(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4422,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1330,(R Z5495 u56 56),Z1330,Z1330⟩,⟨(R u45 Z2297 45),Z6172,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7522,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4631 u103 103) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1489 93),Z5619,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2515 113),Z6516,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3458,Z7735,Z3458,Z3458⟩⟩,⟨⟨Z920,(R (R Z5122 u78 78) u112 112),Z920,Z920⟩,⟨Z1787,(R (R Z5721 u56 56) u96 96),Z1787,Z1787⟩,⟨(R u49 Z2682 49),Z6850,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3707⟩,⟨⟨Z1107,(R (R Z5364 u20 20) u96 96),Z1107,Z1107⟩,⟨Z2031,Z5842,Z2031,Z2031⟩,⟨(R u113 Z2921 113),Z7209,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4172 u78 78) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1149,(R (R Z5399 u20 20) u56 56),Z1149,Z1149⟩,⟨Z2154,Z5960,Z2154,Z2154⟩,⟨(R u124 Z2986 124),Z7285,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z266,(R Z4500 u56 56),Z266,Z266⟩,⟨Z1369,Z5531,Z1369,Z1369⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6248 u88 88),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R Z3261 u128 128),(R Z7549 u44 44),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u12 Z520 12),(R (R Z4694 u56 56) u112 112),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u93 Z1535 93),(R Z5646 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2552 113),Z6608,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3550,Z7783,Z3550,Z3550⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z5156 u78 78) u100 100),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1839 u44 44),(R (R Z5748 u56 56) u96 96),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2771,Z6948,Z2771,Z2771⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4296 u20 20) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1196 u88 88),Z5436,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2183,Z6032,Z2183,Z2183⟩,⟨(R u124 Z3029 124),Z7356,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R (R Z322 u8 8) u15 15),(R (R Z4540 u56 56) u96 96),(R (R Z322 u8 8) u15 15),(R (R Z322 u8 8) u15 15)⟩,⟨Z1407,Z5571,Z1407,Z1407⟩,⟨(R u45 Z2383 45),Z6372,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3327,(R Z7641 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R Z5077 u20 20) u78 78) u96 96),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R Z1627 u16 16),Z5678,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2591 49),Z6683,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3593⟩,⟨⟨Z1018,(R (R Z5179 u56 56) u78 78),Z1018,Z1018⟩,⟨Z1946,(R Z5795 u103 103),Z1946,Z1946⟩,⟨Z2807,Z7039,Z2807,Z2807⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4354 u56 56),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1292 93),(R Z5463 u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2224,Z6101,Z2224,Z2224⟩,⟨(R u124 Z3092 124),(R Z7503 u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4594,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R (R Z1460 u76 76) u96 96),(R (R Z5598 u96 96) u100 100),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u49 Z2498 49),(R Z6464 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3384,(R Z7698 u44 44),Z3384,Z3384⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5104 u78 78) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1737,Z5707,Z1737,Z1737⟩,⟨(R (R Z2652 u20 20) u60 60),Z6829,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3645⟩,⟨⟨(R u29 Z1056 29),(R Z5328 u20 20),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1975,(R (R Z5823 u103 103) u112 112),Z1975,Z1975⟩,⟨Z2869,(R Z7107 u88 88),Z2869,Z2869⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4432 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1341,(R Z5501 u112 112),Z1341,Z1341⟩,⟨(R u45 Z2302 45),Z6189,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7528,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4648 u103 103),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1495 93),Z5624,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2519 113),Z6540,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3493,(R Z7741 u44 44),Z3493,Z3493⟩⟩,⟨⟨Z924,(R Z5129 u78 78),Z924,Z924⟩,⟨Z1811,(R (R Z5726 u96 96) u103 103),Z1811,Z1811⟩,⟨(R u113 Z2714 113),(R Z6863 u44 44),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3715⟩,⟨⟨Z1116,(R (R (R Z5368 u20 20) u96 96) u112 112),Z1116,Z1116⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5848 u56 56),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2942,(R Z7232 u88 88),Z2942,Z2942⟩,Z3888⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4146 u78 78) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1128,(R (R Z5376 u20 20) u100 100),Z1128,Z1128⟩,⟨(R u45 Z2084 45),(R Z5856 u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2966,Z7244,Z2966,Z2966⟩⟩,⟨⟨(R u72 Z173 72),(R Z4455 u56 56),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1350,(R Z5510 u96 96),Z1350,Z1350⟩,⟨(R u45 Z2312 45),Z6200,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3202,Z7534,Z3202,Z3202⟩⟩,⟨⟨Z495,(R Z4659 u56 56),Z495,Z495⟩,⟨(R u29 Z1502 29),(R Z5631 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2525 49),Z6560,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3501,(R Z7750 u44 44),Z3501,Z3501⟩⟩,⟨⟨Z929,(R Z5137 u78 78),Z929,Z929⟩,⟨(R Z1817 u103 103),(R (R Z5733 u96 96) u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2742,Z6870,Z2742,Z2742⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4186 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1158,(R (R Z5410 u20 20) u112 112),Z1158,Z1158⟩,⟨(R Z2160 u44 44),(R Z5984 u88 88),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2992,Z7311,Z2992,Z2992⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4524 u96 96) u103 103),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1383,(R (R Z5538 u56 56) u96 96),Z1383,Z1383⟩,⟨(R u45 Z2333 45),(R Z6268 u44 44),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3280 64),(R Z7567 u88 88),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4704 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1557 29),(R (R Z5655 u96 96) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2557 113),(R Z6632 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3566,Z7806,Z3566,Z3566⟩⟩,⟨⟨Z970,(R Z5164 u78 78),Z970,Z970⟩,⟨(R u109 Z1917 109),(R Z5760 u100 100),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2776,Z6953,Z2776,Z2776⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4322,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1203,(R Z5443 u96 96),Z1203,Z1203⟩,⟨Z2188,Z6052,Z2188,Z2188⟩,⟨(R u124 Z3034 124),Z7390,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4550 u96 96),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1412,(R Z5579 u112 112),Z1412,Z1412⟩,⟨(R u45 Z2396 45),Z6416,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3339,(R Z7654 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R Z693 u16 16),(R Z5089 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5686 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2612 113),Z6756,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3615⟩,⟨⟨Z1029,(R (R Z5186 u78 78) u112 112),Z1029,Z1029⟩,⟨Z1957,(R Z5803 u56 56),Z1957,Z1957⟩,⟨Z2818,(R Z7083 u88 88),Z2818,Z2818⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4380 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1310,(R (R Z5483 u103 103) u112 112),Z1310,Z1310⟩,⟨Z2237,Z6128,Z2237,Z2237⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z7510 u88 88),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4604 u112 112),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u29 Z1477 29),(R (R Z5603 u96 96) u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2508 113),(R Z6484 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3434,(R Z7713 u44 44),Z3434,Z3434⟩⟩,⟨⟨Z883,(R Z5113 u78 78),Z883,Z883⟩,⟨(R Z1761 u100 100),(R (R (R Z5713 u56 56) u96 96) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u124 Z2663 124),Z6839,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3672⟩,⟨⟨(R u93 Z1082 93),(R (R Z5347 u20 20) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1986,(R (R Z5830 u103 103) u112 112),Z1986,Z1986⟩,⟨(R (R Z2890 u88 88) u128 128),Z7202,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4155 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1142 u88 88),(R (R Z5381 u20 20) u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2115 109),(R (R Z5864 u56 56) u112 112),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2971,Z7251,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z221 65),(R Z4470 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1356,Z5520,Z1356,Z1356⟩,⟨(R u109 Z2316 109),Z6212,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3208 u128 128),(R Z7539 u44 44),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4675 u112 112),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u29 Z1506 29),Z5637,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2529 49),Z6579,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3527,(R Z7769 u44 44),Z3527,Z3527⟩⟩,⟨⟨Z933,(R (R Z5141 u78 78) u96 96),Z933,Z933⟩,⟨Z1824,(R (R Z5738 u96 96) u112 112),Z1824,Z1824⟩,⟨(R Z2760 u56 56),Z6906,(R Z2760 u56 56),(R Z2760 u56 56)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4256 u20 20),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1170,(R Z5417 u20 20),Z1170,Z1170⟩,⟨Z2166,Z6000,Z2166,Z2166⟩,⟨Z3015,(R Z7320 u88 88),Z3015,Z3015⟩⟩,⟨⟨(R u72 Z289 72),(R Z4531 u96 96),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1391,(R (R Z5547 u56 56) u100 100),Z1391,Z1391⟩,⟨(R u45 Z2337 45),Z6284,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 (R (R Z3290 u56 56) u60 60) 64),Z7625,(R u64 (R (R Z3290 u56 56) u60 60) 64),(R u64 (R (R Z3290 u56 56) u60 60) 64)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4714 u56 56),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1590 93),(R Z5662 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2577 49),Z6656,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3575,(R Z7825 u44 44),Z3575,Z3575⟩⟩,⟨⟨Z980,(R (R Z5170 u78 78) u103 103),Z980,Z980⟩,⟨Z1928,(R (R Z5769 u100 100) u112 112),Z1928,Z1928⟩,⟨Z2780,(R Z6973 u88 88),Z2780,Z2780⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4332 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z5455 u96 96),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R Z2212 u44 44),Z6068,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3044,Z7492,Z3044,Z3044⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4560 u100 100) u103 103),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u12 Z1419 12),Z5586,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6432,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3353,(R (R Z7667 u44 44) u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z5096 u78 78),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1712,(R Z5694 u56 56),Z1712,Z1712⟩,⟨(R u113 Z2616 113),(R Z6818 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3620⟩,⟨⟨(R Z1036 u88 88),(R (R Z5317 u20 20) u100 100),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1967,(R Z5809 u112 112),Z1967,Z1967⟩,⟨Z2831,Z7087,Z2831,Z2831⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4404 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1323,(R Z5490 u56 56),Z1323,Z1323⟩,⟨Z2241,Z6148,Z2241,Z2241⟩,⟨(R (R u124 Z3104 124) u128 128),(R Z7515 u44 44),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u1 Z415 1),Z4620,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1485 93),(R (R Z5612 u100 100) u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2512 113),Z6504,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3454,Z7725,Z3454,Z3454⟩⟩,⟨⟨(R Z906 u20 20),(R Z5118 u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1770,(R Z5718 u96 96),Z1770,Z1770⟩,⟨(R u124 Z2672 124),Z6844,(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3689⟩,⟨⟨Z1096,(R (R Z5358 u20 20) u112 112),Z1096,Z1096⟩,⟨Z2001,(R Z5837 u103 103),Z2001,Z2001⟩,⟨(R u49 Z2895 49),Z7206,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4167 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1146,(R Z5389 u20 20),Z1146,Z1146⟩,⟨Z2136,Z5886,Z2136,Z2136⟩,⟨(R u124 Z2983 124),Z7257,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z247,(R Z4496 u112 112),Z247,Z247⟩,⟨Z1360,Z5526,Z1360,Z1360⟩,⟨(R u109 Z2322 109),Z6224,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3258 u128 128),Z7543,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z512,Z4687,Z512,Z512⟩,⟨(R u29 Z1510 29),Z5642,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2549 113),Z6592,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3545,(R Z7776 u44 44),Z3545,Z3545⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z5146 u78 78) u96 96),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1831,(R (R (R Z5743 u56 56) u96 96) u112 112),Z1831,Z1831⟩,⟨Z2768,Z6918,Z2768,Z2768⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4272 u20 20) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1192,(R Z5426 u112 112),Z1192,Z1192⟩,⟨Z2177,Z6016,Z2177,Z2177⟩,⟨(R Z3023 u60 60),Z7345,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z316,(R (R Z4536 u96 96) u112 112),Z316,Z316⟩,⟨Z1400,(R Z5564 u103 103),Z1400,Z1400⟩,⟨(R u109 Z2361 109),Z6367,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3321,(R Z7637 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4730,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1594 93),Z5674,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2588 49),Z6676,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3585⟩,⟨⟨Z986,(R (R Z5174 u56 56) u78 78),Z986,Z986⟩,⟨Z1940,(R (R Z5781 u100 100) u112 112),Z1940,Z1940⟩,⟨Z2785,(R Z6994 u44 44),Z2785,Z2785⟩,Z3800⟩⟩,⟨⟨⟨Z88,(R Z4350 u112 112),Z88,Z88⟩,⟨(R u93 Z1281 93),(R (R Z5459 u96 96) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2217,Z6088,Z2217,Z2217⟩,⟨(R u124 Z3086 124),Z7499,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z4572 u100 100) u112 112),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u124 Z1443 124),(R Z5593 u112 112),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u49 Z2493 49),(R Z6452 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3375,(R Z7690 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z5101 u78 78),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1734,(R Z5701 u112 112),Z1734,Z1734⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6823 u88 88),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3639⟩,⟨⟨(R Z1041 u88 88),(R Z5325 u20 20),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1972,Z5816,Z1972,Z1972⟩,⟨(R Z2838 u103 103),Z7091,(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4425 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1333,Z5497,Z1333,Z1333⟩,⟨(R u45 Z2298 45),Z6184,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7523,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4632 u103 103) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1490 93),(R Z5620 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2516 113),Z6520,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3488,Z7737,Z3488,Z3488⟩⟩,⟨⟨Z921,(R (R Z5123 u56 56) u78 78),Z921,Z921⟩,⟨Z1788,(R Z5723 u96 96),Z1788,Z1788⟩,⟨Z2705,Z6852,Z2705,Z2705⟩,Z3708⟩,⟨⟨Z1108,(R (R (R Z5365 u20 20) u96 96) u103 103),Z1108,Z1108⟩,⟨Z2032,(R (R Z5843 u56 56) u112 112),Z2032,Z2032⟩,⟨(R u113 Z2927 113),Z7216,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4174 u56 56) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1151,(R (R Z5403 u20 20) u112 112),Z1151,Z1151⟩,⟨Z2156,Z5963,Z2156,Z2156⟩,⟨(R u124 Z2987 124),Z7307,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z267,Z4507,Z267,Z267⟩,⟨Z1370,(R (R Z5532 u96 96) u100 100),Z1370,Z1370⟩,⟨Z2329,Z6252,Z2329,Z2329⟩,⟨Z3263,(R Z7550 u44 44),Z3263,Z3263⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4695 u56 56) u112 112),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5648 u56 56),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u113 Z2553 113),Z6615,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3553,Z7784,Z3553,Z3553⟩⟩,⟨⟨Z962,(R Z5159 u78 78),Z962,Z962⟩,⟨(R Z1840 u44 44),(R (R Z5749 u56 56) u96 96),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2772,Z6949,Z2772,Z2772⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4306 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1197 u88 88),(R Z5438 u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2184,Z6035,Z2184,Z2184⟩,⟨(R u124 Z3030 124),Z7362,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4545 u96 96),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1408,(R Z5572 u112 112),Z1408,Z1408⟩,⟨(R u45 Z2384 45),Z6384,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3328,(R Z7643 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5078 u20 20) u78 78) u100 100),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5679,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2602 113),Z6684,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3594⟩,⟨⟨Z1019,(R Z5181 u78 78),Z1019,Z1019⟩,⟨Z1948,(R Z5797 u112 112),Z1948,Z1948⟩,⟨(R Z2809 u56 56),(R Z7041 u88 88),(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4362,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1293 93),(R (R Z5468 u100 100) u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2225,Z6103,Z2225,Z2225⟩,⟨(R u124 Z3093 124),(R Z7504 u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4595,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1469 29),(R Z5599 u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2499 49),(R (R Z6468 u44 44) u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3385,Z7699,Z3385,Z3385⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5106 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1755,(R (R Z5708 u96 96) u100 100),Z1755,Z1755⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6830,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,Z3649⟩,⟨⟨(R u29 Z1057 29),(R (R Z5335 u20 20) u112 112),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1976,(R (R Z5824 u56 56) u103 103),Z1976,Z1976⟩,⟨Z2872,(R Z7130 u44 44),Z2872,Z2872⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4450 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1344,(R Z5502 u112 112),Z1344,Z1344⟩,⟨(R u45 Z2306 45),Z6191,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7529,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u12 Z471 12),Z4651,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1497 93),(R Z5626 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2521 113),(R Z6544 u44 44),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3495,Z7742,Z3495,Z3495⟩⟩,⟨⟨Z925,(R Z5132 u78 78),Z925,Z925⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R (R Z5727 u96 96) u103 103) u112 112),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2719 113),(R Z6864 u44 44),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3716⟩,⟨⟨Z1117,(R (R (R Z5369 u20 20) u56 56) u96 96),Z1117,Z1117⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z5849 u56 56),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z2946,(R Z7235 u88 88),Z2946,Z2946⟩,Z3889⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4147 u78 78) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1138,(R (R (R Z5377 u20 20) u100 100) u112 112),Z1138,Z1138⟩,⟨(R u45 Z2089 45),(R Z5858 u56 56),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2967 u60 60),Z7248,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u72 Z179 72),Z4466,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1353,(R Z5516 u112 112),Z1353,Z1353⟩,⟨(R u109 Z2313 109),Z6204,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3205 u128 128),Z7535,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z505,Z4667,Z505,Z505⟩,⟨(R u29 Z1503 29),Z5632,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2526 49),Z6564,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3503,Z7755,Z3503,Z3503⟩⟩,⟨⟨Z930,(R (R (R Z5138 u78 78) u96 96) u100 100),Z930,Z930⟩,⟨Z1819,(R (R Z5734 u56 56) u96 96),Z1819,Z1819⟩,⟨Z2754,Z6876,Z2754,Z2754⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4187 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1160,(R (R Z5411 u20 20) u112 112),Z1160,Z1160⟩,⟨Z2161,Z5988,Z2161,Z2161⟩,⟨Z2997,Z7312,Z2997,Z2997⟩⟩,⟨⟨(R u72 Z277 72),(R Z4526 u96 96),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1384,(R Z5540 u96 96),Z1384,Z1384⟩,⟨(R u45 Z2334 45),Z6272,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 (R (R Z3285 u56 56) u60 60) 64),(R Z7576 u88 88),(R u64 (R (R Z3285 u56 56) u60 60) 64),(R u64 (R (R Z3285 u56 56) u60 60) 64)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4706 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1564 29),(R (R Z5658 u96 96) u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2558 113),(R Z6636 u44 44),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3569,Z7810,Z3569,Z3569⟩⟩,⟨⟨Z971,(R (R Z5166 u78 78) u103 103),Z971,Z971⟩,⟨(R Z1920 u103 103),(R (R (R Z5764 u56 56) u100 100) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2777,Z6956,Z2777,Z2777⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4326 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z5449 u112 112),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2189,(R Z6056 u88 88),Z2189,Z2189⟩,⟨(R u124 Z3035 124),(R Z7489 u88 88),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R Z4551 u96 96),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1413,(R Z5580 u112 112),Z1413,Z1413⟩,⟨(R u109 Z2420 109),Z6420,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3341,(R Z7655 u88 88),Z3341,Z3341⟩⟩,⟨⟨(R Z694 u16 16),(R Z5090 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5688 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2613 113),Z6771,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3616⟩,⟨⟨Z1030,(R (R Z5188 u56 56) u78 78),Z1030,Z1030⟩,⟨Z1961,Z5805,Z1961,Z1961⟩,⟨Z2820,Z7084,Z2820,Z2820⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4384 u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1316,(R Z5486 u103 103),Z1316,Z1316⟩,⟨Z2238,Z6132,Z2238,Z2238⟩,⟨(R (R u124 Z3101 124) u128 128),Z7512,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z406,(R Z4606 u56 56),Z406,Z406⟩,⟨(R u29 Z1479 29),(R (R Z5604 u56 56) u96 96),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u113 Z2509 113),(R Z6488 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3439,(R Z7715 u44 44),Z3439,Z3439⟩⟩,⟨⟨Z900,(R Z5114 u78 78),Z900,Z900⟩,⟨(R Z1762 u100 100),(R (R Z5715 u96 96) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u124 Z2665 124),Z6840,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3675⟩,⟨⟨(R u93 Z1083 93),(R (R Z5348 u20 20) u56 56),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1987,(R (R Z5831 u103 103) u112 112),Z1987,Z1987⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z7203 u88 88),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4156 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1143 u88 88),(R (R Z5385 u20 20) u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z5865 u56 56) u112 112),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2973 124),Z7252,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4472 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1357,(R Z5521 u96 96),Z1357,Z1357⟩,⟨(R u109 Z2318 109),Z6215,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3211,Z7540,Z3211,Z3211⟩⟩,⟨⟨(R Z509 u76 76),(R Z4676 u112 112),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1507 29),(R Z5638 u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2530 49),Z6580,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3528,Z7770,Z3528,Z3528⟩⟩,⟨⟨Z934,(R (R Z5142 u78 78) u96 96),Z934,Z934⟩,⟨Z1825,(R (R Z5739 u56 56) u96 96),Z1825,Z1825⟩,⟨Z2762,Z6907,Z2762,Z2762⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4258 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1174,Z5419,Z1174,Z1174⟩,⟨Z2173,(R Z6004 u44 44),Z2173,Z2173⟩,⟨Z3017,(R Z7332 u88 88),Z3017,Z3017⟩⟩,⟨⟨Z292,(R Z4532 u96 96),Z292,Z292⟩,⟨Z1394,Z5553,Z1394,Z1394⟩,⟨(R u45 Z2338 45),Z6288,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3317,(R Z7634 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u12 Z573 12),(R Z4718 u56 56),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R Z5664 u100 100) u103 103),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2578 49),Z6660,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3578,Z7835,Z3578,Z3578⟩⟩,⟨⟨Z983,(R (R Z5171 u78 78) u103 103),Z983,Z983⟩,⟨Z1931,(R Z5773 u100 100),Z1931,Z1931⟩,⟨Z2781,(R Z6979 u88 88),Z2781,Z2781⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4336,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1254,(R (R Z5456 u96 96) u103 103),Z1254,Z1254⟩,⟨(R Z2213 u44 44),Z6072,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3051,Z7493,Z3051,Z3051⟩⟩,⟨⟨(R u79 Z343 79),(R Z4564 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u12 Z1425 12),(R Z5587 u96 96),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u49 Z2490 49),Z6436,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3357,(R (R Z7668 u44 44) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R (R Z5097 u78 78) u112 112),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨Z1723,Z5696,Z1723,Z1723⟩,⟨(R u113 Z2617 113),(R Z6819 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3632⟩,⟨⟨(R Z1037 u88 88),(R Z5318 u20 20),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1968,(R Z5810 u112 112),Z1968,Z1968⟩,⟨(R Z2834 u103 103),(R Z7088 u44 44),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4406 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1327,Z5493,Z1327,Z1327⟩,⟨(R u124 Z2271 124),Z6156,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3105,Z7516,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z434 65),(R Z4623 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1486 93),(R Z5616 u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2513 113),(R Z6508 u44 44),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3455,Z7733,Z3455,Z3455⟩⟩,⟨⟨(R Z907 u20 20),(R Z5120 u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1774,(R Z5719 u96 96),Z1774,Z1774⟩,⟨(R Z2677 u100 100),Z6848,(R Z2677 u100 100),(R Z2677 u100 100)⟩,Z3690⟩,⟨⟨Z1098,(R (R Z5359 u20 20) u56 56),Z1098,Z1098⟩,⟨Z2003,(R Z5838 u112 112),Z2003,Z2003⟩,⟨(R u49 Z2901 49),Z7207,(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4170 u78 78) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1147 u88 88),(R (R (R Z5392 u20 20) u103 103) u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2144,Z5942,Z2144,Z2144⟩,⟨(R u124 Z2984 124),Z7259,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z256,(R Z4498 u56 56),Z256,Z256⟩,⟨Z1364,(R Z5527 u112 112),Z1364,Z1364⟩,⟨(R u109 Z2323 109),Z6228,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3259 u128 128),Z7544,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u12 Z515 12),Z4688,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1531 93),(R (R Z5643 u56 56) u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2550 113),Z6596,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3546,(R Z7777 u44 44),Z3546,Z3546⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z5147 u78 78) u96 96),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1834,(R (R Z5745 u96 96) u112 112),Z1834,Z1834⟩,⟨Z2769,Z6946,Z2769,Z2769⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4273 u20 20) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1193,(R Z5432 u96 96),Z1193,Z1193⟩,⟨Z2178,Z6020,Z2178,Z2178⟩,⟨(R u124 Z3026 124),Z7353,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z319,(R (R Z4538 u56 56) u96 96),Z319,Z319⟩,⟨Z1402,(R Z5565 u103 103),Z1402,Z1402⟩,⟨(R u109 Z2363 109),Z6369,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3325,(R Z7638 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4731,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5675 u112 112),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2589 49),Z6680,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3589⟩,⟨⟨Z988,(R Z5177 u78 78),Z988,Z988⟩,⟨Z1943,(R (R Z5782 u100 100) u112 112),Z1943,Z1943⟩,⟨Z2787,(R Z7002 u44 44),Z2787,Z2787⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4351 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1286 93),(R (R Z5460 u56 56) u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2220,Z6092,Z2220,Z2220⟩,⟨(R u124 Z3087 124),(R Z7501 u88 88),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4576 u56 56) u100 100),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u124 Z1448 124),(R Z5594 u56 56),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u49 Z2494 49),(R Z6456 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3378,Z7691,Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5102 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,(R Z5703 u56 56),Z1735,Z1735⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z6824 u88 88),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3642⟩,⟨⟨Z1042,(R Z5326 u20 20),Z1042,Z1042⟩,⟨Z1973,(R (R Z5819 u56 56) u103 103),Z1973,Z1973⟩,⟨(R Z2839 u103 103),Z7092,(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3856⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4426 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1335,Z5498,Z1335,Z1335⟩,⟨(R u45 Z2299 45),(R Z6185 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7524 u44 44),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4636 u56 56) u103 103),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1492 93),(R Z5621 u56 56),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2517 113),Z6528,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3489,Z7738,Z3489,Z3489⟩⟩,⟨⟨Z922,(R Z5126 u78 78),Z922,Z922⟩,⟨Z1789,(R Z5724 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2708 113),(R Z6856 u44 44),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3710⟩,⟨⟨Z1111,(R (R Z5366 u20 20) u96 96),Z1111,Z1111⟩,⟨Z2035,(R Z5845 u112 112),Z2035,Z2035⟩,⟨(R u113 Z2933 113),(R Z7227 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4175 u56 56) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1154,(R (R Z5404 u20 20) u56 56),Z1154,Z1154⟩,⟨(R Z2157 u44 44),Z5964,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z2988 124),(R Z7308 u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4516 u96 96) u100 100),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1380,(R (R Z5534 u96 96) u103 103),Z1380,Z1380⟩,⟨(R u45 Z2330 45),Z6256,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3267 64),Z7554,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4696 u56 56) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1553,(R Z5649 u56 56),Z1553,Z1553⟩,⟨(R u113 Z2554 113),Z6616,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3555,Z7785,Z3555,Z3555⟩⟩,⟨⟨Z967,(R (R Z5160 u78 78) u112 112),Z967,Z967⟩,⟨(R u45 Z1873 45),(R Z5752 u96 96),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2773,Z6950,Z2773,Z2773⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4308 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1198 u88 88),(R Z5439 u56 56),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2185,Z6036,Z2185,Z2185⟩,⟨(R u124 Z3031 124),(R Z7363 u44 44),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R Z324 u8 8) u15 15),(R Z4546 u96 96),(R (R Z324 u8 8) u15 15),(R (R Z324 u8 8) u15 15)⟩,⟨Z1409,(R Z5573 u56 56),Z1409,Z1409⟩,⟨(R u45 Z2385 45),(R Z6404 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3333,(R (R Z7645 u44 44) u88 88),Z3333,Z3333⟩⟩,⟨⟨Z688,(R (R (R Z5083 u20 20) u78 78) u112 112),Z688,Z688⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5682 u103 103) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2603 113),Z6692,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3595⟩,⟨⟨Z1023,(R Z5182 u78 78),Z1023,Z1023⟩,⟨Z1949,(R Z5798 u56 56),Z1949,Z1949⟩,⟨(R Z2810 u56 56),Z7042,(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4367,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1304,Z5475,Z1304,Z1304⟩,⟨Z2231,Z6108,Z2231,Z2231⟩,⟨(R u124 Z3094 124),(R (R Z7505 u44 44) u88 88),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u72 Z392 72),Z4596,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u29 Z1470 29),(R (R Z5600 u96 96) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2505 49),(R Z6472 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3386,(R Z7705 u44 44),Z3386,Z3386⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5109 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1756,(R (R (R Z5709 u96 96) u100 100) u103 103),Z1756,Z1756⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6831,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,Z3651⟩,⟨⟨(R u93 Z1070 93),(R (R Z5336 u20 20) u56 56),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1981,(R Z5826 u103 103),Z1981,Z1981⟩,⟨Z2878,(R Z7138 u44 44),Z2878,Z2878⟩,Z3868⟩⟩,⟨⟨⟨Z139,(R Z4451 u112 112),Z139,Z139⟩,⟨Z1345,(R Z5504 u56 56),Z1345,Z1345⟩,⟨(R u45 Z2308 45),Z6192,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3158,Z7531,Z3158,Z3158⟩⟩,⟨⟨(R u12 Z472 12),(R Z4655 u112 112),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5627 u103 103) u112 112),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2522,Z6548,Z2522,Z2522⟩,⟨Z3496,Z7746,Z3496,Z3496⟩⟩,⟨⟨Z926,(R (R Z5133 u78 78) u112 112),Z926,Z926⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R (R Z5728 u56 56) u96 96) u103 103),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2720 113),(R Z6865 u44 44),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3718⟩,⟨⟨Z1119,(R (R Z5371 u20 20) u96 96),Z1119,Z1119⟩,⟨(R u72 Z2072 72),Z5852,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2953,Z7238,Z2953,Z2953⟩,Z3892⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4148 u78 78) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1139,(R (R (R Z5378 u20 20) u56 56) u100 100),Z1139,Z1139⟩,⟨(R u45 Z2090 45),(R Z5859 u56 56),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2968 u60 60),Z7249,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4467,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1354,(R Z5517 u56 56),Z1354,Z1354⟩,⟨(R u109 Z2314 109),(R Z6208 u44 44),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3206 u128 128),Z7536,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4671,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1504 29),(R Z5633 u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2527 49),Z6572,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3505,Z7757,Z3505,Z3505⟩⟩,⟨⟨Z931,(R (R Z5139 u78 78) u96 96),Z931,Z931⟩,⟨Z1821,(R Z5736 u96 96),Z1821,Z1821⟩,⟨(R Z2756 u56 56),Z6887,(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4188 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1165,(R (R Z5413 u20 20) u56 56),Z1165,Z1165⟩,⟨(R Z2162 u44 44),Z5992,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2999,(R Z7313 u44 44),Z2999,Z2999⟩⟩,⟨⟨(R u72 Z285 72),(R Z4527 u96 96),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1385,(R Z5541 u96 96),Z1385,Z1385⟩,⟨(R u45 Z2335 45),Z6276,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 (R (R Z3286 u56 56) u60 60) 64),(R Z7590 u44 44),(R u64 (R (R Z3286 u56 56) u60 60) 64),(R u64 (R (R Z3286 u56 56) u60 60) 64)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4707 u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1566 29),(R (R Z5659 u56 56) u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2575,(R Z6640 u44 44),Z2575,Z2575⟩,⟨Z3572,Z7812,Z3572,Z3572⟩⟩,⟨⟨Z972,(R (R (R Z5167 u78 78) u103 103) u112 112),Z972,Z972⟩,⟨Z1924,(R (R Z5767 u100 100) u103 103),Z1924,Z1924⟩,⟨Z2778,Z6957,Z2778,Z2778⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4327 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z5450 u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z2209,Z6060,Z2209,Z2209⟩,⟨Z3038,Z7490,Z3038,Z3038⟩⟩,⟨⟨(R u72 Z332 72),(R Z4552 u96 96),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1414,(R Z5582 u56 56),Z1414,Z1414⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z6424 u44 44),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3351,(R Z7657 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z5091 u78 78) u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5689 u56 56),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2614 113),Z6798,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3618⟩,⟨⟨Z1031,(R (R Z5189 u56 56) u78 78),Z1031,Z1031⟩,⟨Z1962,Z5806,Z1962,Z1962⟩,⟨Z2822,Z7085,Z2822,Z2822⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4402 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1321,(R Z5487 u103 103),Z1321,Z1321⟩,⟨Z2239,Z6136,Z2239,Z2239⟩,⟨(R u124 Z3102 124),Z7513,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4616,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1483 29),(R Z5606 u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2510 113),Z6496,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3451,Z7719,Z3451,Z3451⟩⟩,⟨⟨(R Z904 u20 20),(R Z5115 u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1763,(R (R Z5716 u96 96) u100 100),Z1763,Z1763⟩,⟨Z2667,(R Z6841 u44 44),Z2667,Z2667⟩,Z3680⟩,⟨⟨Z1091,(R Z5351 u20 20),Z1091,Z1091⟩,⟨Z1996,(R (R Z5833 u56 56) u103 103),Z1996,Z1996⟩,⟨(R (R Z2892 u88 88) u128 128),Z7204,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4159 u78 78) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1144 u88 88),(R (R Z5386 u20 20) u56 56),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2121 109),(R Z5868 u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2975 124),Z7253,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u65 Z232 65),Z4490,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1358,(R Z5522 u100 100),Z1358,Z1358⟩,⟨(R u109 Z2319 109),Z6216,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3216 64),Z7541,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4679 u56 56),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1508 29),(R Z5639 u56 56),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2531 49),Z6584,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3531,Z7773,Z3531,Z3531⟩⟩,⟨⟨Z936,(R (R (R Z5143 u78 78) u96 96) u112 112),Z936,Z936⟩,⟨Z1828,(R Z5741 u96 96),Z1828,Z1828⟩,⟨Z2763,Z6909,Z2763,Z2763⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4262 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1187,(R Z5420 u96 96),Z1187,Z1187⟩,⟨Z2175,Z6008,Z2175,Z2175⟩,⟨Z3018,(R Z7338 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4534 u96 96) u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1395,(R Z5554 u112 112),Z1395,Z1395⟩,⟨(R u45 Z2339 45),(R Z6356 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3319,(R Z7635 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u12 Z579 12),(R Z4719 u56 56),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1592 93),(R (R Z5667 u100 100) u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2579 49),Z6664,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3579,Z7844,Z3579,Z3579⟩⟩,⟨⟨Z984,(R Z5172 u78 78),Z984,Z984⟩,⟨Z1936,(R (R Z5774 u100 100) u112 112),Z1936,Z1936⟩,⟨Z2782,Z6983,Z2782,Z2782⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4342,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1255 29),(R Z5457 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2214 u44 44),Z6080,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u124 Z3080 124),(R Z7494 u44 44),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4568 u100 100),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5590 u103 103),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u49 Z2491 49),Z6440,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3359,(R Z7680 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),(R (R Z5098 u56 56) u78 78),(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨Z1729,(R (R Z5698 u56 56) u112 112),Z1729,Z1729⟩,⟨Z2626,(R Z6820 u88 88),Z2626,Z2626⟩,Z3633⟩,⟨⟨(R Z1038 u88 88),(R (R Z5322 u20 20) u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1969,(R Z5812 u56 56),Z1969,Z1969⟩,⟨(R Z2836 u103 103),Z7089,(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3850⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4418,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1328,(R Z5494 u112 112),Z1328,Z1328⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z6164,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7518,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4627 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1488 93),Z5618,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2514 113),Z6512,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3456,(R Z7734 u44 44),Z3456,Z3456⟩⟩,⟨⟨Z908,(R Z5121 u78 78),Z908,Z908⟩,⟨Z1782,(R (R Z5720 u96 96) u112 112),Z1782,Z1782⟩,⟨Z2681,(R Z6849 u44 44),Z2681,Z2681⟩,Z3691⟩,⟨⟨Z1101,(R (R (R Z5363 u20 20) u96 96) u100 100),Z1101,Z1101⟩,⟨Z2030,(R Z5839 u56 56),Z2030,Z2030⟩,⟨(R u49 Z2902 49),(R Z7208 u44 44),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4171 u78 78) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1148,(R (R Z5398 u20 20) u112 112),Z1148,Z1148⟩,⟨Z2145,Z5956,Z2145,Z2145⟩,⟨(R u124 Z2985 124),Z7266,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z265,(R Z4499 u56 56),Z265,Z265⟩,⟨Z1368,(R Z5528 u56 56),Z1368,Z1368⟩,⟨(R u109 Z2325 109),Z6244,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3260 u128 128),(R Z7546 u44 44),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u12 Z516 12),Z4691,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1533 93),(R Z5645 u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2551 113),(R Z6604 u44 44),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3547,(R Z7778 u44 44),Z3547,Z3547⟩⟩,⟨⟨(R Z959 u20 20),(R (R (R Z5152 u78 78) u100 100) u112 112),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1837,(R (R Z5746 u96 96) u112 112),Z1837,Z1837⟩,⟨Z2770,(R Z6947 u88 88),Z2770,Z2770⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4294 u20 20) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1195 u88 88),Z5434,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2182,Z6024,Z2182,Z2182⟩,⟨(R u124 Z3028 124),Z7354,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R (R Z4539 u56 56) u96 96),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1406,(R Z5567 u112 112),Z1406,Z1406⟩,⟨(R (R Z2381 u78 78) u112 112),Z6371,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3326,(R Z7639 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4732,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u64 Z1624 64),(R Z5676 u56 56),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2590 49),Z6681,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3591⟩,⟨⟨Z1017,(R (R Z5178 u78 78) u112 112),Z1017,Z1017⟩,⟨Z1945,(R Z5788 u100 100),Z1945,Z1945⟩,⟨Z2801,Z7029,Z2801,Z2801⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4352 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1287 93),(R Z5462 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2223,Z6096,Z2223,Z2223⟩,⟨(R u124 Z3088 124),(R Z7502 u88 88),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4584 u100 100),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u124 Z1454 124),Z5596,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u49 Z2497 49),(R Z6460 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3382,Z7694,Z3382,Z3382⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5103 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,(R Z5704 u56 56),Z1736,Z1736⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6826 u88 88),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3644⟩,⟨⟨(R u29 Z1044 29),(R Z5327 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1974,(R Z5822 u103 103),Z1974,Z1974⟩,⟨Z2867,Z7093,Z2867,Z2867⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4428 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1336,(R (R Z5499 u56 56) u112 112),Z1336,Z1336⟩,⟨(R u45 Z2300 45),(R Z6187 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7525,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z459,(R Z4644 u103 103),Z459,Z459⟩,⟨(R u93 Z1493 93),Z5623,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2518 113),Z6536,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3491,Z7739,Z3491,Z3491⟩⟩,⟨⟨Z923,(R (R Z5127 u78 78) u96 96),Z923,Z923⟩,⟨Z1791,(R (R Z5725 u96 96) u103 103),Z1791,Z1791⟩,⟨(R u113 Z2713 113),Z6857,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3713⟩,⟨⟨Z1114,(R (R Z5367 u20 20) u96 96),Z1114,Z1114⟩,⟨Z2041,(R Z5846 u112 112),Z2041,Z2041⟩,⟨(R u113 Z2934 113),(R Z7230 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4183 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1155,(R Z5407 u20 20),Z1155,Z1155⟩,⟨(R Z2158 u44 44),Z5968,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2990,Z7309,Z2990,Z2990⟩⟩,⟨⟨(R Z270 u8 8),(R Z4519 u96 96),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1381,(R Z5535 u96 96),Z1381,Z1381⟩,⟨(R u45 Z2331 45),Z6260,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3268 64),Z7555,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4702 u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1554 29),Z5652,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2555 113),Z6620,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3563,Z7789,Z3563,Z3563⟩⟩,⟨⟨Z968,(R (R Z5161 u56 56) u78 78),Z968,Z968⟩,⟨(R u109 Z1905 109),(R (R Z5756 u100 100) u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2774,Z6951,Z2774,Z2774⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4310 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1199 u88 88),Z5441,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2186,Z6040,Z2186,Z2186⟩,⟨(R u124 Z3032 124),Z7364,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R Z325 u8 8) u15 15),(R Z4547 u96 96),(R (R Z325 u8 8) u15 15),(R (R Z325 u8 8) u15 15)⟩,⟨Z1410,Z5575,Z1410,Z1410⟩,⟨(R u45 Z2393 45),Z6408,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3335,(R Z7646 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z689,(R (R (R Z5084 u20 20) u56 56) u78 78),Z689,Z689⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5683 u56 56) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2604 113),Z6696,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3613⟩,⟨⟨Z1024,(R (R (R Z5183 u56 56) u78 78) u112 112),Z1024,Z1024⟩,⟨Z1951,Z5801,Z1951,Z1951⟩,⟨Z2815,Z7054,Z2815,Z2815⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4375,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1307,(R Z5476 u112 112),Z1307,Z1307⟩,⟨Z2235,Z6120,Z2235,Z2235⟩,⟨(R u124 Z3098 124),(R Z7506 u88 88),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4602 u112 112),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u29 Z1473 29),(R Z5601 u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2506 113),(R Z6476 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3432,Z7709,Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5110 u78 78) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1759 u100 100),(R (R Z5710 u96 96) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u124 Z2659 124),(R Z6832 u44 44),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3656⟩,⟨⟨(R u93 Z1076 93),(R Z5339 u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1983,(R Z5827 u103 103),Z1983,Z1983⟩,⟨(R (R Z2888 u88 88) u128 128),Z7165,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩,Z3874⟩⟩,⟨⟨⟨Z141,(R Z4452 u112 112),Z141,Z141⟩,⟨Z1347,(R Z5505 u56 56),Z1347,Z1347⟩,⟨(R u45 Z2309 45),Z6196,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u64 Z3169 64),(R Z7532 u44 44),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4656 u112 112),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1500,(R (R Z5628 u56 56) u103 103),Z1500,Z1500⟩,⟨(R u49 Z2523 49),Z6552,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3498,(R Z7748 u44 44),Z3498,Z3498⟩⟩,⟨⟨Z927,(R (R Z5134 u56 56) u78 78),Z927,Z927⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5730 u96 96) u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2731,(R Z6866 u44 44),Z2731,Z2731⟩,Z3719⟩,⟨⟨Z1120,(R (R Z5372 u20 20) u96 96),Z1120,Z1120⟩,⟨(R (R (R Z2077 u100 100) u103 103) u112 112),(R (R Z5853 u56 56) u112 112),(R (R (R Z2077 u100 100) u103 103) u112 112),(R (R (R Z2077 u100 100) u103 103) u112 112)⟩,⟨Z2956,Z7239,Z2956,Z2956⟩,(R (R Z4126 u20 20) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26679 ok26679)
