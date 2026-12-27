import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s30621 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 7969876223440722624526) (lf 57349)) (node (lf 86441664369572064459407374) (lf 98966985670696) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4094074909) (lf 711652309242986520) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956932425629850) (lf 698139315632504846) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 40134925950981) (lf 3506487) (lf 118757322850326) (lf 40134925950981)) (node (lf 11745452171) (lf 13087260744) (lf 11745452171) (lf 11745452171)) (node (lf 8412670172895966150788) (lf 6715425577628246376478) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 1071947981182058534) (lf 1876069) (lf 1876069))) (node (node (lf 1220629) (lf 3375481) (lf 101166210285606) (lf 1220629)) (node (lf 62126769446953) (lf 131951865233436) (lf 62126769446953) (lf 62126769446953)) (node (lf 61028197556239) (lf 918828887218683948) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826438324271) (lf 9002650693891923230728) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 13745439023113) (lf 702645109250031640) (lf 129756331606096) (lf 13745439023113)) (node (lf 135802505322663) (lf 123157382692916) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038389123694614) (lf 131948912164936) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 135805189939383) (lf 666609712812425228) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1335443) (lf 3277079) (lf 7305586274501646270484) (lf 1335443)) (node (lf 10625612834976808796184) (lf 1135001675037114412) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592303) (lf 864774696573861912) (lf 4362592303) (lf 4362592303)) (node (lf 16980353237) (lf 698140415546802196) (lf 16980353237) (lf 16980353237))) (node (node (lf 9597722763) (lf 3162439) (lf 972874282441244704) (lf 9597722763)) (node (lf 95119232770189) (lf 138551552344142) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166964745) (lf 1008900880973791272) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798631) (lf 891820488761327684) (lf 7986798631) (lf 7986798631))) (node (node (lf 99516339658901) (lf 3506559) (lf 108863462883376) (lf 99516339658901)) (node (lf 12282405043) (lf 138549069316126) (lf 12282405043) (lf 12282405043)) (node (lf 16107839692) (lf 1008901980485697582) (lf 16107839692) (lf 16107839692)) (node (lf 62129856946225) (lf 747672307484590088) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 48930482233353) (lf 1134996726496591896) (lf 135256305746036) (lf 48930482233353)) (node (lf 3825655849) (lf 12885540928) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002144061571222) (lf 116556688949326) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 729145) (lf 1098955282677235724) (lf 729145) (lf 729145)))) (node (node (node (lf 11074084997) (lf 3522847) (lf 9076680871163843870740) (lf 11074084997)) (node (lf 810742502000967812) (lf 100066497462326) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4362543137) (lf 8265105198911463276568) (lf 4362543137) (lf 4362543137)) (node (lf 15101321375) (lf 16845553686) (lf 15101321375) (lf 15101321375))) (node (node (lf 112710479093899) (lf 3539279) (lf 13959299104) (lf 112710479093899)) (node (lf 26941189316623) (lf 138546921832515) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162629) (lf 116553870278696) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 16846028880) (lf 1941613) (lf 1941613))) (node (node (lf 47830836387863) (lf 11677491246) (lf 7969930289725995352120) (lf 47830836387863)) (node (lf 134702322573461) (lf 95669054717996) (lf 134702322573461) (lf 134702322573461)) (node (lf 48933972254741) (lf 8265096207105371308084) (lf 48933972254741) (lf 48933972254741)) (node (lf 132506990543024) (lf 9076545756577952743432) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 119309428007061) (lf 85767142006812) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565532897460) (lf 116561923440716) (lf 105565532897460) (lf 105565532897460)) (node (lf 48933972287513) (lf 1130485978969063432) (lf 48933972287513) (lf 48933972287513)) (node (lf 9335178535360133824700) (lf 9002983962463372509196) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4764852231) (lf 3359023) (lf 936831191234117654) (lf 4764852231)) (node (lf 8486322024707295297670) (lf 954870336271843392) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630403) (lf 7822239228152575868956) (lf 1630403) (lf 1630403)) (node (lf 843811) (lf 138005084799008) (lf 843811) (lf 843811))) (node (node (lf 9961593105863866925062) (lf 3391835) (lf 96768029491236) (lf 9961593105863866925062)) (node (lf 7010555477762724118670) (lf 131951596797976) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323589) (lf 783720898397323308) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057627309) (lf 5534653800828964536328) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118209782161559) (lf 14362001475) (lf 9002983993249698086980) (lf 118209782161559)) (node (lf 93694038668630720082395158) (lf 11677532206) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330671253) (lf 1080969471201968192) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664576181) (lf 108860778528776) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 51129505521677) (lf 819744752982736926) (lf 51129505521677) (lf 51129505521677)) (node (lf 2056381) (lf 123159664394326) (lf 2056381) (lf 2056381)) (node (lf 680011) (lf 1130484879725854732) (lf 680011) (lf 680011)) (node (lf 925793) (lf 936826793187606542) (lf 925793) (lf 925793))))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 8781587005880947834894) (lf 1106053)) (node (lf 999903581552459918) (lf 10939777064) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8389107741) (lf 864774695634141208) (lf 8389107741) (lf 8389107741)) (node (lf 6510321693) (lf 828747553117241358) (lf 6510321693) (lf 6510321693))) (node (node (lf 9740205152082650513412) (lf 3473723) (lf 9076897045045469675542) (lf 9740205152082650513412)) (node (lf 26941055131685) (lf 963882476215304259) (lf 26941055131685) (lf 26941055131685)) (node (lf 98531217821732469624815622) (lf 864777995108745246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 1130512369932877872) (lf 7852564517) (lf 7852564517))) (node (node (lf 46731190542357) (lf 3187075) (lf 114360350015526) (lf 46731190542357)) (node (lf 106114751783085) (lf 94568603549726) (lf 106114751783085) (lf 106114751783085)) (node (lf 100949364644900102929465358) (lf 819750794927980590) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438094895) (lf 6789068426640514777096) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 31338296188951) (lf 107212584583192) (lf 8781713142954398154832) (lf 31338296188951)) (node (lf 9076653869361651925142) (lf 105565330604086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110881991) (lf 1135023662652096584) (lf 122610110881991) (lf 122610110881991)) (node (lf 1112522164304265398) (lf 81373255860236) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 872488965) (lf 3522841) (lf 972858889278324756) (lf 872488965)) (node (lf 1351843) (lf 918841538044854318) (lf 1351843) (lf 1351843)) (node (lf 4228243487) (lf 1080947480969412632) (lf 4228243487) (lf 4228243487)) (node (lf 16980353181) (lf 10403086356) (lf 16980353181) (lf 16980353181))) (node (node (lf 13624270987) (lf 3342663) (lf 12348489760) (lf 13624270987)) (node (lf 97318390243469) (lf 1080980466318344259) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933703852041) (lf 819754091852234792) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911015) (lf 1071964473856475204) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516339626117) (lf 13087473688) (lf 129754184122416) (lf 99516339626117)) (node (lf 16308953267) (lf 12080021544) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 1008901982499110958) (lf 1728595) (lf 1728595)) (node (lf 7584194641) (lf 891787497707929608) (lf 7584194641) (lf 7584194641))) (node (node (lf 84628054252200188107210772) (lf 107212853018652) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 31339638497305) (lf 131954281152576) (lf 31339638497305) (lf 31339638497305)) (node (lf 1777753) (lf 8265105231896812109908) (lf 1777753) (lf 1777753)) (node (lf 1007731) (lf 6789149493632830849036) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13221601413) (lf 3195173) (lf 114359142055956) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 963870381587324982) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557171377) (lf 774704900767809564) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510223393) (lf 138000520839200) (lf 6510223393) (lf 6510223393))) (node (node (lf 112711552966797) (lf 3375445) (lf 1098997064119549984) (lf 112711552966797)) (node (lf 61026049777679) (lf 10200875032) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 138546787188776) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792233005) (lf 16846258284) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47832447049751) (lf 12214362166) (lf 9002983986652628320312) (lf 47832447049751)) (node (lf 134702591025301) (lf 11543314476) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632852) (lf 1135006070600597556) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 9002803816279254106120) (lf 16443662515) (lf 16443662515))) (node (node (lf 972878684850667656) (lf 1080949679992627228) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 105565532881048) (lf 138552156323916) (lf 105565532881048) (lf 105565532881048)) (node (lf 123709622509781) (lf 1130493675550572552) (lf 123709622509781) (lf 123709622509781)) (node (lf 8523849841) (lf 134149814779916) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 9597689991) (lf 3178801) (lf 90170020102166) (lf 9597689991)) (node (lf 31339370061863) (lf 1135012667535679552) (lf 31339370061863) (lf 31339370061863)) (node (lf 46734412161093) (lf 85770363273244) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 1130500274499485732) (lf 1990885) (lf 1990885))) (node (node (lf 86871016292486) (lf 3539291) (lf 108862657576996) (lf 86871016292486)) (node (lf 8781505959783715618958) (lf 10469310492) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121509793800333) (lf 9297969755648862617644) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127393965) (lf 7231754255613330292744) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 100615985488007) (lf 15033172035) (lf 7969930297422576746566) (lf 100615985488007)) (node (lf 93696104730989123407757334) (lf 117659421818926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406036) (lf 954868679756595264) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041812513980628) (lf 118756383326216) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 85837127663780156267462668) (lf 107212987498526) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056383) (lf 131956428636256) (lf 2056383) (lf 2056383)) (node (lf 1810635) (lf 747682759690207244) (lf 1810635) (lf 1810635)) (node (lf 3162371) (lf 6125057700878335901710) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597573) (lf 3244301) (lf 130851414065166) (lf 1597573)) (node (lf 53328528793629) (lf 819749701120606252) (lf 53328528793629) (lf 53328528793629)) (node (lf 16980123837) (lf 7527046284777389129752) (lf 16980123837) (lf 16980123837)) (node (lf 8389369933) (lf 891797947900542990) (lf 8389369933) (lf 8389369933))) (node (node (lf 83572078723204) (lf 3408193) (lf 11006148640) (lf 83572078723204)) (node (lf 59926403915789) (lf 1135019269370642508) (lf 59926403915789) (lf 59926403915789)) (node (lf 126457193447558) (lf 1134993975838097438) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906676901) (lf 1071953478740197424) (lf 15906676901) (lf 15906676901))) (node (node (lf 83418980840616371656237074) (lf 3473789) (lf 129753513033766) (lf 83418980840616371656237074)) (node (lf 105564995961004) (lf 105563719991326) (lf 105564995961004) (lf 105564995961004)) (node (lf 53331750412365) (lf 7822284274044454305838) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080995317913796782) (lf 6051207670890045292552) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 48932092846103) (lf 819744752580083736) (lf 134154915053656) (lf 48932092846103)) (node (lf 1515577) (lf 116560447045686) (lf 1515577) (lf 1515577)) (node (lf 135804250415255) (lf 1080987063388209224) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986913369) (lf 738667307118886924) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1409392645) (lf 3473693) (lf 9002749779680795328532) (lf 1409392645)) (node (lf 29140078370853) (lf 1080971124630487086) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575599) (lf 918817895323631640) (lf 12953575599) (lf 12953575599)) (node (lf 6510338079) (lf 738675561106538518) (lf 6510338079) (lf 6510338079))) (node (node (lf 24740957888523) (lf 3375437) (lf 13153894432) (lf 24740957888523)) (node (lf 130303739076749) (lf 1080981565829988419) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231115) (lf 1135006070465789992) (lf 5302231115) (lf 5302231115)) (node (lf 1108016365720617126) (lf 972886381565771846) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7822122132367603810436) (lf 10940039198) (lf 9076897059339120836656) (lf 7822122132367603810436)) (node (lf 64325255864357) (lf 13690830888) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309199059) (lf 864790092957876276) (lf 16309199059) (lf 16309199059)) (node (lf 132507192107185) (lf 6789140484234552836104) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84122774184073) (lf 810733699330375708) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543145) (lf 639048) (lf 4362543145) (lf 4362543145)) (node (lf 48934106603545) (lf 9298240000213807661152) (lf 48934106603545) (lf 48934106603545)) (node (lf 2072701) (lf 101164465455116) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7231862348606289805445) (lf 3211559) (lf 130851816718356) (lf 7231862348606289805445)) (node (lf 88859811120682653817520134) (lf 1080963973643788342) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115624304816) (lf 1080949679992406044) (lf 106115624304816) (lf 106115624304816)) (node (lf 1013431976714764496) (lf 108862053597216) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 918828892453707914) (lf 3539285) (lf 16509747232) (lf 918828892453707914)) (node (lf 97318524510375) (lf 100065759117336) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114897932) (lf 117653516173352) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873069) (lf 16846323828) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 84023517546408279848181766) (lf 13087801408) (lf 134152767569976) (lf 84023517546408279848181766)) (node (lf 9002857885867424759956) (lf 117659287601196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311307530389) (lf 864791192469504054) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007157) (lf 7969822176946659196936) (lf 2007157) (lf 2007157))) (node (node (lf 221195) (lf 107212853723164) (lf 221195) (lf 221195)) (node (lf 1007677) (lf 15033172046) (lf 1007677) (lf 1007677)) (node (lf 1008925627905638552) (lf 828747552714588168) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1040481) (lf 8781325797102559870990) (lf 1040481) (lf 1040481)))) (node (node (node (lf 10134610055) (lf 3391797) (lf 9076590800270807924758) (lf 10134610055)) (node (lf 26940786647049) (lf 112163272884296) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681079912863791333380) (lf 864777994169024542) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 792724804284579878) (lf 1990887) (lf 1990887))) (node (node (lf 783713206178758790) (lf 3514795) (lf 129753378816036) (lf 783713206178758790)) (node (lf 35737416622125) (lf 100066027552796) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707800064226900869260) (lf 7822284272944942678060) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007368015970476) (lf 9002641686692668473352) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 6715326495144419672198) (lf 16107044931) (lf 129755660517446) (lf 6715326495144419672198)) (node (lf 105015777091751) (lf 11677974574) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 9298167925027583557696) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041811574325428) (lf 129751499767816) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 990895282651873428) (lf 1080950779504255006) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1400987) (lf 16107159664) (lf 1400987) (lf 1400987)) (node (lf 1827019) (lf 972854493581082636) (lf 1827019) (lf 1827019)) (node (lf 3227907) (lf 7969741115451901263886) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597575) (lf 3211535) (lf 9003083042754686468110) (lf 1597575)) (node (lf 35736342732825) (lf 918841537910636588) (lf 35736342732825) (lf 35736342732825)) (node (lf 12684992669) (lf 7084360455804573614104) (lf 12684992669) (lf 12684992669)) (node (lf 15101305037) (lf 16845488142) (lf 15101305037) (lf 15101305037))) (node (node (lf 10201669766) (lf 3227973) (lf 1071947978161569824) (lf 10201669766)) (node (lf 90673421238059478307602444) (lf 117653516173379) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933166964805) (lf 1134993975972691998) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 891813891691561016) (lf 1892455) (lf 1892455))) (node (node (lf 99516339626131) (lf 3383707) (lf 7969822198936891752496) (lf 99516339626131)) (node (lf 131954281685164) (lf 116558836432926) (lf 131954281685164) (lf 131954281685164)) (node (lf 62127843418185) (lf 1008901980485648430) (lf 62127843418185) (lf 62127843418185)) (node (lf 131407344877742) (lf 7969669054559328321544) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 31337759285257) (lf 918817891968114712) (lf 130857722298476) (lf 31337759285257)) (node (lf 35737953558569) (lf 138550679928886) (lf 35737953558569) (lf 35737953558569)) (node (lf 122609976533143) (lf 131949851967560) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986683961) (lf 936825693675978764) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 4630683653) (lf 3408159) (lf 7969822183543728963604) (lf 4630683653)) (node (lf 88255274414891845003001860) (lf 963869282075697204) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819226783) (lf 1134990677303214104) (lf 12819226783) (lf 12819226783)) (node (lf 8523604047) (lf 891797948437413910) (lf 8523604047) (lf 8523604047))) (node (node (lf 9887797112474035109892) (lf 3490125) (lf 13288128544) (lf 9887797112474035109892)) (node (lf 8707709976289488486540) (lf 1135039055815114819) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1053954476615417994) (lf 100064014286888) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726059) (lf 1130534361642156102) (lf 15906726059) (lf 15906726059))) (node (node (lf 7822230220957885309060) (lf 11544059948) (lf 7674737348549831868472) (lf 7822230220957885309060)) (node (lf 93091568025198314593337380) (lf 15033172008) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309182611) (lf 1008905279020531764) (lf 16309182611) (lf 16309182611)) (node (lf 132507124990128) (lf 9076536749378697986056) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 119307280507017) (lf 85766739353628) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107974297) (lf 16107044936) (lf 101717107974297) (lf 101717107974297)) (node (lf 48934106505241) (lf 698134917183275016) (lf 48934106505241) (lf 48934106505241)) (node (lf 1139548161054703836) (lf 107761535320076) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2617319431) (lf 3326247) (lf 792716001010778134) (lf 2617319431)) (node (lf 819750800901554310) (lf 105557948653632) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 581699) (lf 783712101901647900) (lf 581699) (lf 581699)) (node (lf 123709958062288) (lf 1269792) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 25840603750411) (lf 3473751) (lf 91270471270436) (lf 25840603750411)) (node (lf 97318524477583) (lf 10201186328) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886871749) (lf 117656200593448) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823949) (lf 1108019656671526939) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 100615985504407) (lf 13690830915) (lf 9002902928456405270596) (lf 100615985504407)) (node (lf 1499191) (lf 11543756844) (lf 1499191) (lf 1499191)) (node (lf 134704738771141) (lf 100064014434358) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389566517) (lf 7969876220142187741192) (lf 8389566517) (lf 8389566517))) (node (node (lf 1269899) (lf 878296495940796446) (lf 1269899) (lf 1269899)) (node (lf 1564861) (lf 123159530176596) (lf 1564861) (lf 1564861)) (node (lf 761939) (lf 16845438984) (lf 761939) (lf 761939)) (node (lf 1024097) (lf 792711602964267022) (lf 1024097) (lf 1024097)))) (node (node (node (lf 13355901063) (lf 3359031) (lf 7969876227838769135638) (lf 13355901063)) (node (lf 3020251147) (lf 131954482479176) (lf 3020251147) (lf 3020251147)) (node (lf 1026937276964839618) (lf 86869874638878) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1925315) (lf 936839992360697894) (lf 1925315) (lf 1925315))) (node (node (lf 14161191059) (lf 3285391) (lf 7969786164642314584102) (lf 14161191059)) (node (lf 62126769446959) (lf 10469621788) (lf 62126769446959) (lf 62126769446959)) (node (lf 61028331806795) (lf 954857684640268332) (lf 61028331806795) (lf 61028331806795)) (node (lf 69826572574799) (lf 6493893499862860808200) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7896026205551489900678) (lf 16913031292) (lf 9076870049835984470086) (lf 7896026205551489900678)) (node (lf 135802102669463) (lf 112162266251316) (lf 135802102669463) (lf 135802102669463)) (node (lf 103366625961301253300994070) (lf 1135012667670364224) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8523800631) (lf 78074720927756) (lf 8523800631) (lf 8523800631))) (node (node (lf 18144022421519) (lf 94568939094056) (lf 18144022421519) (lf 18144022421519)) (node (lf 1548349) (lf 702645109988229144) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 1062934733606715404) (lf 2056403) (lf 2056403)) (node (lf 3514795) (lf 8781442890692871716878) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3227913) (lf 107761669537806) (lf 155653)) (node (lf 855771350710796430) (lf 100066497314856) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8389107765) (lf 711652312464211992) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 85221680873486) (lf 1810525) (lf 1810525))) (node (node (lf 40134926082057) (lf 3522871) (lf 9076770944255903072278) (lf 40134926082057)) (node (lf 15772016811) (lf 112155421147171) (lf 15772016811) (lf 15772016811)) (node (lf 1630279) (lf 8855256897381701435422) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 1130534359494672422) (lf 7315693637) (lf 7315693637))) (node (node (lf 15944596496403) (lf 3424633) (lf 9076626837863919976486) (lf 15944596496403)) (node (lf 11216124826914795126824) (lf 138548935098396) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 61028197523471) (lf 918828890439909420) (lf 61028197523471) (lf 61028197523471)) (node (lf 61030076637231) (lf 5534689829625983565832) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 31337759301653) (lf 878287699444989976) (lf 130855843250256) (lf 31337759301653)) (node (lf 135801968320663) (lf 131953475846196) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748167) (lf 138546787237960) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805928259798) (lf 6124985642184786214924) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 1597587) (lf 3375385) (lf 7969669061156398088212) (lf 1597587)) (node (lf 10625756967207516209176) (lf 107213927465004) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4228309039) (lf 9298023787849274884120) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 85222083526676) (lf 14832803997) (lf 14832803997))) (node (node (lf 11476770955) (lf 3211591) (lf 11811553312) (lf 11476770955)) (node (lf 130303739125925) (lf 8456355907) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933703852101) (lf 819750793317302312) (lf 48933703852101) (lf 48933703852101)) (node (lf 6912794663) (lf 13154607172) (lf 6912794663) (lf 6912794663))) (node (node (lf 117108525703317) (lf 3539327) (lf 114361021104176) (lf 117108525703317)) (node (lf 12148170899) (lf 10604232734) (lf 12148170899) (lf 12148170899)) (node (lf 131956429430988) (lf 954858786970566702) (lf 131956429430988) (lf 131956429430988)) (node (lf 7584211025) (lf 792708304429383688) (lf 7584211025) (lf 7584211025))) (node (node (lf 48932092911641) (lf 1134990677303123992) (lf 9076897093423981297774) (lf 48932092911641)) (node (lf 3825655833) (lf 116561118134336) (lf 3825655833) (lf 3825655833)) (node (lf 9076770979996205891734) (lf 1080987063388209230) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693418338862694456) (lf 6789140486433576091660) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 13221568645) (lf 3277089) (lf 7969885233938512265236) (lf 13221568645)) (node (lf 1026919682631049378) (lf 100060390514742) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4362477601) (lf 1134990677437808664) (lf 4362477601) (lf 4362477601)) (node (lf 14967038111) (lf 1130537656955863062) (lf 14967038111) (lf 14967038111))) (node (node (lf 112711552835723) (lf 3178833) (lf 1071971067906097184) (lf 112711552835723)) (node (lf 61026184060967) (lf 138551552360572) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388872717) (lf 117653516124200) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930637) (lf 14496784472) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 30238247673863) (lf 13087653934) (lf 114361557975096) (lf 30238247673863)) (node (lf 103916265447589) (lf 98967589650476) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135043605) (lf 9298167918430513791028) (lf 64327135043605) (lf 64327135043605)) (node (lf 111830139851395719213236274) (lf 6789194527430081380360) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 119309428007049) (lf 954848888547205148) (lf 119309428007049) (lf 119309428007049)) (node (lf 864792845495992472) (lf 117661435084876) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 5973385241) (lf 85221278220296) (lf 5973385241) (lf 5973385241)) (node (lf 8523800687) (lf 9076770938758344933388) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 2617434119) (lf 3457327) (lf 972859988789952534) (lf 2617434119)) (node (lf 26940786663461) (lf 963875879145463872) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663171) (lf 864776895597117468) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 747687708499165220) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 96217938911371) (lf 3440987) (lf 9002803831672416895012) (lf 96217938911371)) (node (lf 8781505959783715651750) (lf 138548666662936) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724033677) (lf 810742495758942252) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590605) (lf 630578716770140168) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 100615985488019) (lf 14362894422) (lf 129755526299716) (lf 100615985488019)) (node (lf 93696104730989123407855654) (lf 112161863598126) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470204565) (lf 1135012667535720512) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664461525) (lf 7969930263337716285448) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 85837127537679366701088780) (lf 819741998096760862) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564851) (lf 131955757547606) (lf 1564851) (lf 1564851)) (node (lf 104576584825608356753915930) (lf 85221546655756) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 925761) (lf 9529720846) (lf 925761) (lf 925761))))) (node (node (node (node (lf 1138821) (lf 3457291) (lf 118756785979406) (lf 1138821)) (node (lf 8191210140077751713934) (lf 783720904101576748) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559221) (lf 954846689523728408) (lf 12953559221) (lf 12953559221)) (node (lf 6241820749) (lf 882790748645785614) (lf 6241820749) (lf 6241820749))) (node (node (lf 79791760605869319544422404) (lf 3522875) (lf 747687700647411744) (lf 79791760605869319544422404)) (node (lf 26941055082509) (lf 1080976068271767619) (lf 26941055082509) (lf 26941055082509)) (node (lf 127008023044231) (lf 864777998329970718) (lf 127008023044231) (lf 127008023044231)) (node (lf 6778560549) (lf 936845489918836784) (lf 6778560549) (lf 6778560549))) (node (node (lf 46732801155093) (lf 3219847) (lf 118758396592166) (lf 46732801155093)) (node (lf 132503030849709) (lf 95668115193886) (lf 132503030849709) (lf 132503030849709)) (node (lf 100949364644899552838074382) (lf 7896026214343152943150) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192090799) (lf 7969660047360073564168) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 48930482233367) (lf 774708756306296856) (lf 9076897076931306881104) (lf 48930482233367)) (node (lf 9076626847213796245654) (lf 12214403126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610110881943) (lf 116556688949320) (lf 122610110881943) (lf 122610110881943)) (node (lf 135805122822326) (lf 9002677717688710758412) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 1409359877) (lf 3375389) (lf 9932374036) (lf 1409359877)) (node (lf 1368227) (lf 107214061289518) (lf 1368227) (lf 1368227)) (node (lf 8523341871) (lf 1134990677303164952) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 16845537300) (lf 1826911) (lf 1826911))) (node (node (lf 13624500363) (lf 3408201) (lf 1071957873766367264) (lf 13624500363)) (node (lf 130304007577765) (lf 1135023662652096579) (lf 130304007577765) (lf 130304007577765)) (node (lf 12101460473106039095364) (lf 864790088797028392) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16577781959) (lf 1107993270875504708) (lf 16577781959) (lf 16577781959))) (node (node (lf 117108525670533) (lf 10940022812) (lf 130853695766576) (lf 117108525670533)) (node (lf 8929043885775664726162) (lf 12214255656) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 7084369478396991160372) (lf 5839167571) (lf 5839167571)) (node (lf 62129722499121) (lf 936823494652723208) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 84628054252196339615170568) (lf 774704902311346204) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3825639465) (lf 138551351017536) (lf 3825639465) (lf 3825639465)) (node (lf 53332287348821) (lf 9298167936022699835476) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072827) (lf 91268860657676) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11074183301) (lf 3227941) (lf 118757188632596) (lf 11074183301)) (node (lf 1368103) (lf 963877534855512118) (lf 1368103) (lf 1368103)) (node (lf 869299194305118384) (lf 783712100156768284) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 106389051217826615441096736) (lf 107756703186971) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 774704907278172292) (lf 3391829) (lf 15838576672) (lf 774704907278172292)) (node (lf 91276186993368266130636814) (lf 94568200896536) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827885064449117683724) (lf 8456306728) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 110016382146554406048989228) (lf 15973179502) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 84022336846697872777953286) (lf 13087719478) (lf 9076770962947600744504) (lf 84022336846697872777953286)) (node (lf 134702322458773) (lf 112161729380396) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974708232082422267924) (lf 864791188845625398) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577880275) (lf 7231952413996934955016) (lf 16577880275) (lf 16577880275))) (node (node (lf 972878684850651272) (lf 1080971123422527516) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516157) (lf 13691240524) (lf 516157) (lf 516157)) (node (lf 119311441764505) (lf 747682759421771784) (lf 119311441764505) (lf 119311441764505)) (node (lf 8523849825) (lf 135249326424076) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 10134560903) (lf 3211569) (lf 9076536757075279380502) (lf 10134560903)) (node (lf 26940786663433) (lf 107215269642304) (lf 26940786663433) (lf 26940786663433)) (node (lf 55531042086981) (lf 918820091125661724) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876163) (lf 828752501791981604) (lf 1876163) (lf 1876163))) (node (node (lf 95667109314694) (lf 3318163) (lf 114360215797796) (lf 95667109314694)) (node (lf 8781505959233624260750) (lf 94568469331996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886822541) (lf 810742499382820908) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167116) (lf 7969624018563054534664) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 118208171532423) (lf 15033983072) (lf 114362497499206) (lf 118208171532423)) (node (lf 93696104730988573316399126) (lf 123156980039726) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002017000365523092) (lf 9298113881832055013440) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041812513980596) (lf 8781623031379431981064) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 103914386137229) (lf 918821190502998046) (lf 103914386137229) (lf 103914386137229)) (node (lf 1466539) (lf 138553498501216) (lf 1466539) (lf 1466539)) (node (lf 2056413) (lf 891797947766325260) (lf 2056413) (lf 2056413)) (node (lf 3187075) (lf 6493992582353198022670) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 3260685) (lf 134149948997646) (lf 1138823)) (node (lf 35736342749209) (lf 94562832375852) (lf 35736342749209) (lf 35736342749209)) (node (lf 12685058221) (lf 7527055291976643887128) (lf 12685058221) (lf 12685058221)) (node (lf 6241755165) (lf 1130512367651176462) (lf 6241755165) (lf 6241755165))) (node (node (lf 83572078723204) (lf 3547567) (lf 792724797103849504) (lf 83572078723204)) (node (lf 90671650296583557193433100) (lf 112158642372675) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1035945575395639430) (lf 963857190132301854) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 1130534360165761072) (lf 16443547845) (lf 16443547845))) (node (node (lf 83418980840616371656237060) (lf 3506557) (lf 135251071254566) (lf 83418980840616371656237060)) (node (lf 131953275027628) (lf 10603790366) (lf 131953275027628) (lf 131953275027628)) (node (lf 62127843434573) (lf 8855301942174068244526) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080995317913796782) (lf 6493929528659879837704) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 18143619751945) (lf 878307490654584856) (lf 135254426697816) (lf 18143619751945)) (node (lf 31339772813353) (lf 117659958689846) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116164807) (lf 1135030259721961544) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986913337) (lf 828739301008474124) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 2483134469) (lf 3490077) (lf 91269397528596) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 1135002771931029550) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575583) (lf 954846689524039704) (lf 12953575583) (lf 12953575583)) (node (lf 6376054863) (lf 747682760361295894) (lf 6376054863) (lf 6376054863))) (node (node (lf 42333143932939) (lf 3391821) (lf 1071964470836232224) (lf 42333143932939)) (node (lf 6936768500368374268044) (lf 1135024762163740739) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 99740291179273090748661770) (lf 98964502642728) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449976939) (lf 13288824902) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822230220957885309074) (lf 10603749406) (lf 7305793459875714990136) (lf 7822230220957885309074)) (node (lf 64325255864341) (lf 639016) (lf 64325255864341) (lf 64325255864341)) (node (lf 14295916691) (lf 918833285130944564) (lf 14295916691) (lf 14295916691)) (node (lf 132507191877809) (lf 7969732104954111623176) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 101715094462613) (lf 819744752848519196) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362543129) (lf 14227767368) (lf 4362543129) (lf 4362543129)) (node (lf 6510288983) (lf 1080987064327864416) (lf 6510288983) (lf 6510288983)) (node (lf 8389566573) (lf 9076626823570268815372) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1105927) (lf 3227943) (lf 134150351650836) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 1135007172595253302) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115624272048) (lf 85770363011100) (lf 106115624272048) (lf 106115624272048)) (node (lf 1013431976714764496) (lf 138001997414432) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7527046286980775231620) (lf 3359063) (lf 1108016358136594464) (lf 7527046286980775231620)) (node (lf 97318524510351) (lf 105563317338136) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724082885) (lf 8456355880) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127639757) (lf 16510050422) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 87421443301523) (lf 589891) (lf 135252279214136) (lf 87421443301523)) (node (lf 9002839869819446395028) (lf 123156845821996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470319301) (lf 963870381587365942) (lf 134704470319301) (lf 134704470319301)) (node (lf 8389566579) (lf 101164197019656) (lf 8389566579) (lf 8389566579))) (node (node (lf 1286299) (lf 89620801191966) (lf 1286299) (lf 1286299)) (node (lf 516147) (lf 16107044942) (lf 516147) (lf 516147)) (node (lf 119311374647448) (lf 882790748243132424) (lf 119311374647448) (lf 119311374647448)) (node (lf 1040449) (lf 9002686725987477143566) (lf 1040449) (lf 1040449)))) (node (node (node (lf 11208351879) (lf 3424565) (lf 7305739397988488773654) (lf 11208351879)) (node (lf 31338833158153) (lf 116553870278723) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681115941660810297348) (lf 86866250760222) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 1130500274633703462) (lf 1892547) (lf 1892547))) (node (node (lf 1543675923) (lf 3162467) (lf 134151425392676) (lf 1543675923)) (node (lf 62125695688749) (lf 105563585773596) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707854109071898132620) (lf 9298023798844391161900) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298226494919463764140) (lf 9076428662987640897544) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7895918115861830975622) (lf 16107724912) (lf 134153707094086) (lf 7895918115861830975622)) (node (lf 105015777091735) (lf 100067638165556) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426915254295) (lf 1008911878103760960) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023543) (lf 130851011411976) (lf 2023543) (lf 2023543))) (node (node (lf 990895282651873420) (lf 1134993975838007326) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056363) (lf 16912466044) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 10403020812) (lf 2056415) (lf 2056415)) (node (lf 3293443) (lf 91268994875406) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204363) (lf 3244303) (lf 9076897040647423164430) (lf 1204363)) (node (lf 53328528777241) (lf 94568939372588) (lf 53328528777241) (lf 53328528777241)) (node (lf 16980091053) (lf 810731500642664472) (lf 16980091053) (lf 16980091053)) (node (lf 16980386013) (lf 1062934733740933134) (lf 16980386013) (lf 16980386013))) (node (node (lf 10201669764) (lf 3260741) (lf 1107976775717404704) (lf 10201669764)) (node (lf 97318390292645) (lf 131948912164931) (lf 97318390292645) (lf 97318390292645)) (node (lf 40136939708425) (lf 783720896249823272) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927751) (lf 12349300792) (lf 7449927751) (lf 7449927751))) (node (node (lf 117108525670547) (lf 3408255) (lf 101166881374256) (lf 117108525670547)) (node (lf 1466419) (lf 117658348077086) (lf 1466419) (lf 1466419)) (node (lf 12396716465226540220488) (lf 1135002771931070510) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1974385) (lf 82472499068936) (lf 1974385) (lf 1974385))) (node (node (lf 48929945329673) (lf 918841536568459288) (lf 134156257230956) (lf 48929945329673)) (node (lf 35737953558553) (lf 12214845494) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116066455) (lf 138546921832520) (lf 135804116066455) (lf 135804116066455)) (node (lf 958553) (lf 972854491231813644) (lf 958553) (lf 958553)))) (node (node (node (lf 4630814725) (lf 3440927) (lf 101165002326036) (lf 4630814725)) (node (lf 99517413499013) (lf 1080962874132160564) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 83571340066840) (lf 1581121) (lf 1581121)) (node (lf 6375989279) (lf 936833944711200790) (lf 6375989279) (lf 6375989279))) (node (node (lf 9887797121270128132100) (lf 3359055) (lf 1062958370958917664) (lf 9887797121270128132100)) (node (lf 8707709974640019669132) (lf 131949851967555) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 105557948629032) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 1098987171132375110) (lf 16040943819) (lf 16040943819))) (node (node (lf 1237015) (lf 11543273516) (lf 7969885253729721565240) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 16107044904) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8929188018558074372242) (lf 1080962874132201524) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1085498367919390896) (lf 7969741112153366380552) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 119309428007063) (lf 107212853280796) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288719513) (lf 16912449608) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973401625) (lf 698139315229851656) (lf 5973401625) (lf 5973401625)) (node (lf 1139548161054703804) (lf 7969885229540465754124) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4764803079) (lf 3440941) (lf 828744798566613014) (lf 4764803079)) (node (lf 1035927981531652258) (lf 107215269199936) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 614467) (lf 810733699665920028) (lf 614467) (lf 614467)) (node (lf 123709823844560) (lf 2056224) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 25840603750407) (lf 3490135) (lf 9002758795676143108132) (lf 25840603750407)) (node (lf 131403519221927) (lf 116558433779736) (lf 131403519221927) (lf 131403519221927)) (node (lf 112713566560397) (lf 123153758814248) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823917) (lf 1108019659154571380) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118208171548823) (lf 639043) (lf 9076689904751377694788) (lf 118208171548823)) (node (lf 31339772698647) (lf 98967723868206) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307415701) (lf 8265105215404137693238) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852433461) (lf 107761266884616) (lf 7852433461) (lf 7852433461))) (node (node (lf 1286173) (lf 783715955963707422) (lf 1286173) (lf 1286173)) (node (lf 1548467) (lf 131955623329876) (lf 1548467) (lf 1548467)) (node (lf 761931) (lf 1130537656016338952) (lf 761931) (lf 761931)) (node (lf 1024065) (lf 828740400520101902) (lf 1024065) (lf 1024065)))) (node (node (node (lf 13356032135) (lf 3408183) (lf 107762206408726) (lf 13356032135)) (node (lf 11745468587) (lf 138546787188803) (lf 11745468587) (lf 11745468587)) (node (lf 954875284410613892) (lf 774706002158518302) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1990851) (lf 11141341222) (lf 1990851) (lf 1990851))) (node (node (lf 12013723795) (lf 3482023) (lf 96768163708966) (lf 12013723795)) (node (lf 35737416605737) (lf 116558702215196) (lf 35737416605737) (lf 35737416605737)) (node (lf 61028331806791) (lf 963864884029227052) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826572574767) (lf 7305550239107557474312) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7896026205551422750854) (lf 1335422) (lf 9076897071433748742214) (lf 7896026205551422750854)) (node (lf 100617327796375) (lf 12080234548) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151126) (lf 954875276826345544) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 8781289767206029213708) (lf 7986667575) (lf 7986667575))) (node (node (lf 34636831121423) (lf 107213926793256) (lf 34636831121423) (lf 34636831121423)) (node (lf 4362575925) (lf 702645113209454616) (lf 4362575925) (lf 4362575925)) (node (lf 1728667) (lf 1071941932861472780) (lf 1728667) (lf 1728667)) (node (lf 3547567) (lf 9076590795872761413646) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155655) (lf 3260681) (lf 108861181181966) (lf 155655)) (node (lf 999886538786652302) (lf 13086818344) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094009373) (lf 810731499300388888) (lf 4094009373) (lf 4094009373)) (node (lf 6510321749) (lf 747682759824424974) (lf 6510321749) (lf 6510321749))) (node (node (lf 9740061028098481635332) (lf 3391803) (lf 129752439291926) (lf 9740061028098481635332)) (node (lf 8633859947400709554314) (lf 112155421147203) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 47834058006599) (lf 9297978755151535980574) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693605) (lf 828759098861748272) (lf 7315693605) (lf 7315693605))) (node (node (lf 46731190509587) (lf 3449251) (lf 107763280150566) (lf 46731190509587)) (node (lf 11216124835161333678120) (lf 10470015004) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 100949364644900102929465414) (lf 954857687458938924) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438291535) (lf 666607513789169672) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 48929945346069) (lf 878288798956634136) (lf 134154378182736) (lf 48929945346069)) (node (lf 7010591510958326464662) (lf 138550545711156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415315) (lf 8456355912) (lf 135804250415315) (lf 135804250415315)) (node (lf 135805928259766) (lf 6789068428839538032652) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 7158066364012550996100) (lf 3408153) (lf 828743699054985236) (lf 7158066364012550996100)) (node (lf 303139) (lf 819750800632234030) (lf 303139) (lf 303139)) (node (lf 4228309023) (lf 864774699795087384) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 882790749048438804) (lf 16980353229) (lf 16980353229))) (node (node (lf 13624254603) (lf 3227975) (lf 1071953475719790624) (lf 13624254603)) (node (lf 130303739125901) (lf 13087260750) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120437257) (lf 95662343831592) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 16845930564) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516071190661) (lf 3342721) (lf 118759067680816) (lf 99516071190661)) (node (lf 16308936883) (lf 11543085096) (lf 16308936883) (lf 16308936883)) (node (lf 16107962577) (lf 963865986225324078) (lf 16107962577) (lf 16107962577)) (node (lf 7584210993) (lf 828737101985218568) (lf 7584210993) (lf 7584210993))) (node (node (lf 48932092846089) (lf 711654507528044572) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953542185) (lf 117660629778496) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002144061472918) (lf 123153758814286) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1024123) (lf 90169349013516) (lf 1024123) (lf 1024123)))) (node (node (node (lf 10000375941) (lf 3326241) (lf 108861583835156) (lf 10000375941)) (node (lf 1026915284114751620) (lf 918834390481076278) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 96716463925156082222497824) (lf 711654508266242076) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1843297) (lf 1107970730551590934) (lf 1843297) (lf 1843297))) (node (node (lf 95118293049477) (lf 3211601) (lf 1107999865461932064) (lf 95118293049477)) (node (lf 61026184060943) (lf 85772107743256) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551661581) (lf 123151745351720) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930605) (lf 16846094424) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 47832447000599) (lf 12080930868) (lf 9076734934150581715000) (lf 47832447000599)) (node (lf 101716973625493) (lf 100067101294636) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632900) (lf 9298239976024551850036) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577896691) (lf 7969786148149640167432) (lf 16577896691) (lf 16577896691))) (node (node (lf 972861642219094152) (lf 963856087936163868) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101717040857240) (lf 123158993305676) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510288921) (lf 137997836353544) (lf 6510288921) (lf 6510288921)) (node (lf 115457101795695841518534718) (lf 129751768203276) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4764917767) (lf 3506479) (lf 10066591766) (lf 4764917767)) (node (lf 31338833174565) (lf 963877535526600768) (lf 31338833174565) (lf 31338833174565)) (node (lf 1728707) (lf 918820090991411228) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 747687706351681572) (lf 1892581) (lf 1892581))) (node (node (lf 96217938911367) (lf 3473755) (lf 101166076067876) (lf 96217938911367)) (node (lf 8781442908838841073806) (lf 10201579544) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323533) (lf 7527082324569524437036) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590573) (lf 6051162634893771505672) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118208171532435) (lf 15033172003) (lf 134153572876356) (lf 118208171532435)) (node (lf 93696104730989123407855638) (lf 11677581358) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406084) (lf 105561572573248) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664461493) (lf 114358336749576) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 85837127663781805736280084) (lf 878307491057238046) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564843) (lf 138552827412566) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 137998104789004) (lf 1827037) (lf 1827037)) (node (lf 794689) (lf 1071934784021987342) (lf 794689) (lf 794689))))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 8781623034677966864398) (lf 1204357)) (node (lf 18144022470681) (lf 878297596391964716) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953559213) (lf 1080947480969150488) (lf 12953559213) (lf 12953559213)) (node (lf 8389369941) (lf 882783600545136654) (lf 8389369941) (lf 8389369941))) (node (node (lf 9740205152083657170950) (lf 3350935) (lf 828752495148040224) (lf 9740205152083657170950)) (node (lf 59926672416805) (lf 1080976073842098252) (lf 59926672416805) (lf 59926672416805)) (node (lf 126458200121538) (lf 1134993975838048286) (lf 126458200121538) (lf 126458200121538)) (node (lf 16443613413) (lf 11812429872) (lf 16443613413) (lf 16443613413))) (node (node (lf 46731190509573) (lf 3416479) (lf 8781623047872106397734) (lf 46731190509573)) (node (lf 132504104607919) (lf 98966650126366) (lf 132504104607919) (lf 132504104607919)) (node (lf 1712209) (lf 819750798149206062) (lf 1712209) (lf 1712209)) (node (lf 132507192058031) (lf 81372987424776) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 31337759301641) (lf 783715955561054232) (lf 129756868477016) (lf 31337759301641)) (node (lf 9076653869361651826838) (lf 112162400469046) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415303) (lf 1135024762163740744) (lf 135804250415303) (lf 135804250415303)) (node (lf 1112522164304265398) (lf 9076464693983683182604) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2483101701) (lf 3391773) (lf 1098959680723746836) (lf 2483101701)) (node (lf 1400995) (lf 954870335063883822) (lf 1400995) (lf 1400995)) (node (lf 8523341855) (lf 83571340017688) (lf 8523341855) (lf 8523341855)) (node (lf 6510338135) (lf 1071941933398343700) (lf 6510338135) (lf 6510338135))) (node (node (lf 7453250302387237781643) (lf 3457353) (lf 891820483057057824) (lf 7453250302387237781643)) (node (lf 103915728511117) (lf 1135023667417153620) (lf 103915728511117) (lf 103915728511117)) (node (lf 12101460473106039078920) (lf 98960878764072) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16577781927) (lf 936857579513495579) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136348821) (lf 10469531676) (lf 135251742343216) (lf 117110136348821)) (node (lf 1482805) (lf 12885426216) (lf 1482805) (lf 1482805)) (node (lf 7718215763) (lf 7822284277342989189172) (lf 7718215763) (lf 7718215763)) (node (lf 7583965233) (lf 972852292208558088) (lf 7583965233) (lf 7583965233))) (node (node (lf 84628054252200188107210760) (lf 878296495806578716) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3825639449) (lf 12885934144) (lf 3825639449) (lf 3825639449)) (node (lf 48934106603593) (lf 1135023662786642004) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056435) (lf 96766418878476) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221666949) (lf 3309861) (lf 9002983966861419020308) (lf 13221666949)) (node (lf 30239724216359) (lf 1008906383028650038) (lf 30239724216359) (lf 30239724216359)) (node (lf 869299194305118384) (lf 819740897712603164) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123710025179345) (lf 107762541953056) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 918820095354028164) (lf 3424597) (lf 15972810784) (lf 918820095354028164)) (node (lf 91277957943850287122169894) (lf 95667712540696) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114947084) (lf 1135019264605519912) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091627) (lf 16846274670) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 84023517546408279848181778) (lf 12886237248) (lf 129754720993336) (lf 84023517546408279848181778)) (node (lf 6936804533563976614036) (lf 11543363628) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400518164) (lf 864791189248278582) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880243) (lf 7305739390291907379208) (lf 16577880243) (lf 16577880243))) (node (node (lf 237595) (lf 1134992876326379548) (lf 237595) (lf 237595)) (node (lf 499763) (lf 14227767374) (lf 499763) (lf 499763)) (node (lf 123709622509721) (lf 1130494775062216712) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523849793) (lf 7674521152677973508110) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 11208302727) (lf 3244337) (lf 91269531746326) (lf 11208302727)) (node (lf 31338833174537) (lf 112155286896675) (lf 31338833174537) (lf 31338833174537)) (node (lf 46734412128261) (lf 954848891365916700) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876131) (lf 11007123492) (lf 1876131) (lf 1876131))) (node (node (lf 95668115988618) (lf 3375457) (lf 118758262374436) (lf 95668115988618)) (node (lf 1450033) (lf 95667980976156) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132676) (lf 864785691287486508) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368016167084) (lf 76974940848136) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118209782210711) (lf 16107044899) (lf 9076734941847163109446) (lf 118209782210711)) (node (lf 101717107957927) (lf 131953073193006) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 954868682575216704) (lf 1761367) (lf 1761367)) (node (lf 1135041812513849524) (lf 9002983960264349253640) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 846763051944411276) (lf 918841536971112478) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1466523) (lf 15033417824) (lf 1466523) (lf 1466523)) (node (lf 1810587) (lf 936833944040112140) (lf 1810587) (lf 1810587)) (node (lf 3195139) (lf 90169483231246) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204359) (lf 3293453) (lf 135249460641806) (lf 1204359)) (node (lf 53328528793625) (lf 107213927022636) (lf 53328528793625) (lf 53328528793625)) (node (lf 12685058205) (lf 783709906502271000) (lf 12685058205) (lf 12685058205)) (node (lf 8389369885) (lf 936833944174329870) (lf 8389369885) (lf 8389369885))) (node (node (lf 9195012228) (lf 3178821) (lf 828753594659684384) (lf 9195012228)) (node (lf 90673421184014633310388236) (lf 112163273293900) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1035945575395639430) (lf 9298239963929923944478) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547813) (lf 1107982275759226928) (lf 16443547813) (lf 16443547813))) (node (node (lf 86321931657363) (lf 3539325) (lf 9076897053841562697766) (lf 86321931657363)) (node (lf 1080969475564880044) (lf 112160789856286) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 62127843434569) (lf 864786794422992942) (lf 62127843434569) (lf 62127843434569)) (node (lf 131957436268718) (lf 6789077433839769534472) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 31338296188949) (lf 83567716098072) (lf 9003074076237361938520) (lf 31338296188949)) (node (lf 31339772813337) (lf 123157516910646) (lf 31339772813337) (lf 31339772813337)) (node (lf 118211661586583) (lf 123153758814280) (lf 118211661586583) (lf 118211661586583)) (node (lf 974937) (lf 882782497342226444) (lf 974937) (lf 974937)))) (node (node (node (lf 4630618117) (lf 3522845) (lf 7231952420594004721684) (lf 4630618117)) (node (lf 88255274414894044227608610) (lf 1135014320159031342) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819292335) (lf 963853888912998424) (lf 12819292335) (lf 12819292335)) (node (lf 8523604055) (lf 792718756635082774) (lf 8523604055) (lf 8523604055))) (node (node (lf 42334217805837) (lf 3440973) (lf 936857579513495584) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 1135024766928781398) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772262603) (lf 100060390408232) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 16845946950) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230218758660702340) (lf 13087522846) (lf 7674728341350577111096) (lf 7822230218758660702340)) (node (lf 64324987297813) (lf 14227767336) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 954862082686779444) (lf 16309215443) (lf 16309215443)) (node (lf 132507057660081) (lf 90169080578056) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 119307280507029) (lf 819740898585133084) (lf 119307280507029) (lf 119307280507029)) (node (lf 3825541145) (lf 14362001480) (lf 3825541145) (lf 3825541145)) (node (lf 53332287348761) (lf 1135030259856408672) (lf 53332287348761) (lf 53332287348761)) (node (lf 114852565098911132447113276) (lf 7305793435686459179020) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1006706695) (lf 3260711) (lf 135249863294996) (lf 1006706695)) (node (lf 100617059360903) (lf 100066497904694) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115490054320) (lf 6641602571436743295004) (lf 106115490054320) (lf 106115490054320)) (node (lf 123709958095064) (lf 114359611818016) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 918828892453707908) (lf 3408215) (lf 6494001601647080685604) (lf 918828892453707908)) (node (lf 131403519221931) (lf 10201137176) (lf 131403519221931) (lf 131403519221931)) (node (lf 130306155323595) (lf 1135023662652096552) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307900154029) (lf 16846340214) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118207768879251) (lf 1597512) (lf 9076897063737167347768) (lf 118207768879251)) (node (lf 9002857884217955877012) (lf 131952938975276) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 117112149942421) (lf 1008906378532159542) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852679253) (lf 9002839845076273135624) (lf 7852679253) (lf 7852679253))) (node (node (lf 1302683) (lf 107212987236382) (lf 1302683) (lf 1302683)) (node (lf 417835) (lf 16912449614) (lf 417835) (lf 417835)) (node (lf 123159866671256) (lf 1130522262853320712) (lf 123159866671256) (lf 123159866671256)) (node (lf 8523751521) (lf 9076473702282449567758) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 13355835527) (lf 3473717) (lf 7969822184643240591382) (lf 13355835527)) (node (lf 31339370061833) (lf 117653516124227) (lf 31339370061833) (lf 31339370061833)) (node (lf 125908377247941) (lf 1080950779504033822) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892515) (lf 828753601303609382) (lf 1892515) (lf 1892515))) (node (node (lf 10134659219) (lf 3309923) (lf 135250937036836) (lf 10134659219)) (node (lf 35737416622121) (lf 10469572636) (lf 35737416622121) (lf 35737416622121)) (node (lf 8707854107422429315212) (lf 864785694911365164) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007367613317292) (lf 6051171642093026263048) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7896026205551489900690) (lf 16912769148) (lf 135253218738246) (lf 7896026205551489900690)) (node (lf 101717107859607) (lf 105565196386356) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 9298239982621621616704) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986896951) (lf 134149546344456) (lf 7986896951) (lf 7986896951))) (node (node (lf 8117414155484147122316) (lf 86869874860062) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056347) (lf 702645107438092312) (lf 2056347) (lf 2056347)) (node (lf 1826971) (lf 9396248588) (lf 1826971) (lf 1826971)) (node (lf 3449251) (lf 7969786151448175050766) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335435) (lf 3277077) (lf 675621310113693716) (lf 1335435)) (node (lf 53330676293661) (lf 107213927071788) (lf 53330676293661) (lf 53330676293661)) (node (lf 16980091037) (lf 810731501045317656) (lf 16980091037) (lf 16980091037)) (node (lf 15101304989) (lf 1071941932995690510) (lf 15101304989) (lf 15101304989))) (node (node (lf 1006739467) (lf 3293509) (lf 828759092217905184) (lf 1006739467)) (node (lf 97318390292621) (lf 131954482479182) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933703852103) (lf 864785690750451752) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927719) (lf 16845832248) (lf 7449927719) (lf 7449927719))) (node (node (lf 117110136283283) (lf 3441023) (lf 9002839867066505691184) (lf 117110136283283)) (node (lf 3691421747) (lf 123155906297886) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353741) (lf 95665967923246) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584211053) (lf 9076473698983914684424) (lf 7584211053) (lf 7584211053))) (node (node (lf 48932092846101) (lf 963853888912908312) (lf 135255768875116) (lf 48932092846101)) (node (lf 4362543159) (lf 12885491776) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061571270) (lf 1135019264605536332) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958521) (lf 9395503116) (lf 958521) (lf 958521)))) (node (node (node (lf 9463472261) (lf 3473695) (lf 7969876226739257507860) (lf 9463472261)) (node (lf 125906229502117) (lf 1135006073083625524) (lf 125906229502117) (lf 125906229502117)) (node (lf 35737953509409) (lf 7896161310237346398232) (lf 35737953509409) (lf 35737953509409)) (node (lf 8523603999) (lf 972862741730230294) (lf 8523603999) (lf 8523603999))) (node (node (lf 9887797121271134789636) (lf 3408207) (lf 1071965570347876384) (lf 9887797121271134789636)) (node (lf 8707709976289488437388) (lf 131954482593904) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388921925) (lf 105561572507688) (lf 44535388921925) (lf 44535388921925)) (node (lf 15772246187) (lf 972891879123910736) (lf 15772246187) (lf 15772246187))) (node (node (lf 30238247673875) (lf 13087637548) (lf 108863999754296) (lf 30238247673875)) (node (lf 93091568025198314593222676) (lf 16912449576) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1744981) (lf 1135006070465953844) (lf 1744981) (lf 1744981)) (node (lf 1085498367919390896) (lf 91268592222216) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 101715094446217) (lf 918820090991370268) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288703129) (lf 1032264) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510288981) (lf 1130484879457419272) (lf 6510288981) (lf 6510288981)) (node (lf 1139548161054572732) (lf 108861046964236) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1543626759) (lf 3457325) (lf 882787994900365334) (lf 1543626759)) (node (lf 1035923583015338118) (lf 918841539252813888) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 680003) (lf 810733700068573212) (lf 680003) (lf 680003)) (node (lf 843877) (lf 130852286480416) (lf 843877) (lf 843877))) (node (node (lf 43433863667727) (lf 3539287) (lf 9076545771971115532324) (lf 43433863667727)) (node (lf 131403519221903) (lf 117657945423896) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886871693) (lf 138546921832488) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091597) (lf 1130538762775740532) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 100615582834823) (lf 1597518) (lf 114362363281476) (lf 100615582834823)) (node (lf 65424767508519) (lf 100067235512366) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771093) (lf 1008906380545622070) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329169461) (lf 9002893888271801679880) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 18143888187405) (lf 810737553727979550) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548459) (lf 138552693194836) (lf 1548459) (lf 1548459)) (node (lf 778323) (lf 1130538755527983112) (lf 778323) (lf 778323)) (node (lf 8389533793) (lf 882783596853854222) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 7305658333200028598407) (lf 3424567) (lf 108861718052886) (lf 7305658333200028598407)) (node (lf 11611234443) (lf 138551552344136) (lf 11611234443) (lf 11611234443)) (node (lf 1026932878448541828) (lf 7527046288075924013086) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990819) (lf 16845684774) (lf 1990819) (lf 1990819))) (node (node (lf 14161207443) (lf 3506547) (lf 9002803832771928522790) (lf 14161207443)) (node (lf 62125695672361) (lf 117658213859356) (lf 62125695672361) (lf 62125695672361)) (node (lf 44535523106831) (lf 1135001672419442732) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856700463) (lf 7969633025762309292040) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1253401) (lf 1032259) (lf 118761215164496) (lf 1253401)) (node (lf 135801968418967) (lf 116560312827956) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511405016791359471638) (lf 1080976068271767624) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 69826975031351) (lf 9076437672385918910476) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 86441664369572614550798358) (lf 95668450738216) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362575917) (lf 711652308840333336) (lf 4362575917) (lf 4362575917)) (node (lf 2056395) (lf 1098955283147685900) (lf 2056395) (lf 2056395)) (node (lf 3383707) (lf 8781478919489890746382) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 114358739402766) (lf 77978150488493595035746308)) (node (lf 999903581552459926) (lf 138549404860456) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8389107757) (lf 819738698689347608) (lf 8389107757) (lf 8389107757)) (node (lf 6510321741) (lf 792718756098211854) (lf 6510321741) (lf 6510321741))) (node (node (lf 9740205143286557491204) (lf 3440955) (lf 135249997512726) (lf 9740205143286557491204)) (node (lf 1417261) (lf 954875276826345539) (lf 1417261) (lf 1417261)) (node (lf 98531217785703672605851654) (lf 819742002056183838) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 891809493645049904) (lf 7852564549) (lf 7852564549))) (node (node (lf 29139004497941) (lf 3539321) (lf 108862791794726) (lf 29139004497941)) (node (lf 11216124835161333661736) (lf 10603528222) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 100948774286038799349235726) (lf 1135001672554086444) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438291503) (lf 6493920521460625080328) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 18143619768329) (lf 89620398538776) (lf 135253889826896) (lf 18143619768329)) (node (lf 9076653869361651925158) (lf 12080627764) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748119) (lf 1080980466318344264) (lf 119311441748119) (lf 119311441748119)) (node (lf 135805928128694) (lf 7969660049559096819724) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 1089541) (lf 3424537) (lf 891794094777696276) (lf 1089541)) (node (lf 319523) (lf 918829986596020270) (lf 319523) (lf 319523)) (node (lf 8523341879) (lf 954846689523990552) (lf 8523341879) (lf 8523341879)) (node (lf 14832738461) (lf 891797948303196180) (lf 14832738461) (lf 14832738461))) (node (node (lf 11476787339) (lf 3293511) (lf 972878680487821344) (lf 11476787339)) (node (lf 103915728511141) (lf 963886874261880899) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933166948361) (lf 95665967710248) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 1062957274601717828) (lf 16040911047) (lf 16040911047))) (node (node (lf 117110136316053) (lf 10201096216) (lf 8781623053369664536624) (lf 117110136316053)) (node (lf 12282388627) (lf 11677319208) (lf 12282388627) (lf 12282388627)) (node (lf 131956429430988) (lf 8855446057362144362542) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856716849) (lf 882780298318970888) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84626873552489231146975240) (lf 878288799225069596) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4362543157) (lf 123158187999296) (lf 4362543157) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 1135039055815114830) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040507) (lf 9002749775282748817420) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11074117765) (lf 3178789) (lf 9076689878363098628116) (lf 11074117765)) (node (lf 1026919682161262724) (lf 954863187500105782) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115691389105) (lf 7822131141761518780444) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510288929) (lf 1107967979960582166) (lf 6510288929) (lf 6510288929))) (node (node (lf 112710479093893) (lf 3244369) (lf 14496235552) (lf 112710479093893)) (node (lf 61026049810447) (lf 86871619387416) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827939109294114947140) (lf 131948912115752) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722466349) (lf 15838961772) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 30238650327047) (lf 12215148598) (lf 118759604551736) (lf 30238650327047)) (node (lf 134702591025317) (lf 105564659515436) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762089264516544363790356) (lf 1080962875072053300) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662547) (lf 96766150443016) (lf 16443662547) (lf 16443662547))) (node (node (lf 972878684850667668) (lf 963877533110681628) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105565532897432) (lf 131955086458956) (lf 105565532897432) (lf 105565532897432)) (node (lf 5973286937) (lf 738675560167014408) (lf 5973286937) (lf 5973286937)) (node (lf 1040509) (lf 130851279847436) (lf 1040509) (lf 1040509)))) (node (node (node (lf 4765048839) (lf 3522863) (lf 1107967979624333334) (lf 4765048839)) (node (lf 22542605918217) (lf 1080971125838446656) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 954848888547246108) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 1130494776941264932) (lf 1925349) (lf 1925349))) (node (node (lf 783713206178758790) (lf 3490139) (lf 107763145932836) (lf 783713206178758790)) (node (lf 8781505959783715651726) (lf 86871887822876) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306960629957) (lf 8264952087519248678956) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 6789032397843495747592) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118209782145171) (lf 15033720928) (lf 135253084520516) (lf 118209782145171)) (node (lf 93696104703966975552176150) (lf 116559910174766) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8117540287063797563540) (lf 918839882334961728) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664330421) (lf 8781587002582412951560) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 85837127663781805736280076) (lf 86866250981406) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564827) (lf 14362329174) (lf 1564827) (lf 1564827)) (node (lf 1810643) (lf 738675560435449868) (lf 1810643) (lf 1810643)) (node (lf 14167666970339222224960) (lf 1107963581577822222) (lf 14167666970339222224960) (lf 14167666970339222224960))))) (node (node (node (node (lf 1335429) (lf 3195149) (lf 129751902421006) (lf 1335429)) (node (lf 35736342749213) (lf 810742501865848876) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953559197) (lf 774702703623634968) (lf 12953559197) (lf 12953559197)) (node (lf 6241820701) (lf 1130511268139532302) (lf 6241820701) (lf 6241820701))) (node (node (lf 9740205152083657170948) (lf 3375425) (lf 972867685371379744) (lf 9740205152083657170948)) (node (lf 59926672416781) (lf 1135019264605519939) (lf 59926672416781) (lf 59926672416781)) (node (lf 117661100425350) (lf 86869874901022) (lf 117661100425350) (lf 117661100425350)) (node (lf 15906676933) (lf 16845766704) (lf 15906676933) (lf 15906676933))) (node (node (lf 46732801187861) (lf 3441021) (lf 9002983976757023670310) (lf 46732801187861)) (node (lf 132504104607917) (lf 100066161770526) (lf 132504104607917) (lf 132504104607917)) (node (lf 44535523156041) (lf 7527136368864564609070) (lf 44535523156041) (lf 44535523156041)) (node (lf 131957436268774) (lf 675614713043927048) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 48929945346057) (lf 810737553325326360) (lf 130856380121176) (lf 48929945346057)) (node (lf 9076653868811560468630) (lf 12214452278) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441649815) (lf 117656200593480) (lf 119311441649815) (lf 119311441649815)) (node (lf 974965) (lf 82472767504396) (lf 974965) (lf 974965)))) (node (node (node (lf 4630585349) (lf 3440925) (lf 90169885884436) (lf 4630585349)) (node (lf 1466531) (lf 963865983540813870) (lf 1466531) (lf 1466531)) (node (lf 12953575607) (lf 918817892102406168) (lf 12953575607) (lf 12953575607)) (node (lf 8523620447) (lf 85222217744406) (lf 8523620447) (lf 8523620447))) (node (node (lf 1155085) (lf 3244363) (lf 936856480001851424) (lf 1155085)) (node (lf 130304007577741) (lf 116561319805012) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 954862082686615592) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 936857584546742342) (lf 15503777959) (lf 15503777959))) (node (node (lf 6641530511650192507012) (lf 13087506460) (lf 9076870037741356564528) (lf 6641530511650192507012)) (node (lf 31339638464533) (lf 589864) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150867) (lf 9298023803242437673012) (lf 14430150867) (lf 14430150867)) (node (lf 132507192107217) (lf 9127067656) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 84628054252200188107194376) (lf 878297595318222876) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 35737953443865) (lf 13690830920) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973401685) (lf 1008923972731666518) (lf 5973401685) (lf 5973401685)) (node (lf 2056427) (lf 9002803818478277361676) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221798021) (lf 3162407) (lf 129752305074196) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 1080963977066709046) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115624304824) (lf 954848888546983964) (lf 106115624304824) (lf 106115624304824)) (node (lf 123709890961617) (lf 138001863180320) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 918828891447050372) (lf 3473749) (lf 16375513120) (lf 918828891447050372)) (node (lf 91277957943850287122169870) (lf 98966247473176) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939107644646129676) (lf 112158642372648) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057873101) (lf 16375832692) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 84023517546404981246148614) (lf 12885450816) (lf 130854232637496) (lf 84023517546404981246148614)) (node (lf 9002857885867424759972) (lf 116559775957036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307530437) (lf 7822284278442500816950) (lf 119311307530437) (lf 119311307530437)) (node (lf 9224480056519836713138) (lf 7674674271766769500168) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 253979) (lf 1135014318951071772) (lf 253979) (lf 253979)) (node (lf 499755) (lf 14362001486) (lf 499755) (lf 499755)) (node (lf 123709622493337) (lf 1130500272620437512) (lf 123709622493337) (lf 123709622493337)) (node (lf 1040497) (lf 7969669057857863204878) (lf 1040497) (lf 1040497)))) (node (node (node (lf 13355786375) (lf 3375413) (lf 9076545764274534137878) (lf 13355786375)) (node (lf 31339370061861) (lf 112155286896707) (lf 31339370061861) (lf 31339370061861)) (node (lf 97926090784102505085681668) (lf 819741997224230942) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925351) (lf 1062939682415673380) (lf 1925351) (lf 1925351))) (node (node (lf 95668115988614) (lf 3408225) (lf 9002983975657512042532) (lf 95668115988614)) (node (lf 26941189365801) (lf 98966515908636) (lf 26941189365801) (lf 26941189365801)) (node (lf 8117504253868195217548) (lf 7527136367765052981292) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8855504637150434525356) (lf 8781280757807751200776) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118209782145159) (lf 16107462768) (lf 118760544075846) (lf 118209782145159)) (node (lf 101717107957911) (lf 138550143057966) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254343) (lf 963875881829974080) (lf 65426915254343) (lf 65426915254343)) (node (lf 1103514964915290292) (lf 9076770936559321677832) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 990878240020267148) (lf 963857187447791646) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056371) (lf 138554572243056) (lf 2056371) (lf 2056371)) (node (lf 1827027) (lf 972854491231772684) (lf 1827027) (lf 1827027)) (node (lf 3219847) (lf 6494001589552452780046) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335431) (lf 3162383) (lf 8781713106670514438158) (lf 1335431)) (node (lf 53330676293663) (lf 918828892922937388) (lf 53330676293663) (lf 53330676293663)) (node (lf 16980091061) (lf 6715425574329711493144) (lf 16980091061) (lf 16980091061)) (node (lf 15101305045) (lf 10403037198) (lf 15101305045) (lf 15101305045))) (node (node (lf 83572078723204) (lf 3195205) (lf 11140382752) (lf 83572078723204)) (node (lf 90673421238059478307651596) (lf 116553870327875) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535120453701) (lf 1080950780444147742) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 882806692436803640) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516071190675) (lf 3359103) (lf 7674674293757002055728) (lf 99516071190675)) (node (lf 131954281685166) (lf 10603839518) (lf 131954281685166) (lf 131954281685166)) (node (lf 53331750395977) (lf 954858784151896110) (lf 53331750395977) (lf 53331750395977)) (node (lf 131957436235950) (lf 7674521149379438624776) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 48930482233365) (lf 107212584845336) (lf 9076897081329353392216) (lf 48930482233365)) (node (lf 3825655861) (lf 131953610063926) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068487) (lf 1135039055815114824) (lf 135804653068487) (lf 135804653068487)) (node (lf 974905) (lf 891789696731185164) (lf 974905) (lf 974905)))) (node (node (node (lf 2483200005) (lf 3359007) (lf 7305739396888977145876) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 98960878886964) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819292319) (lf 1080947480969461784) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 828747553654112278) (lf 6376054815) (lf 6376054815))) (node (node (lf 9887652997285959254020) (lf 3457357) (lf 972886377069330464) (lf 9887652997285959254020)) (node (lf 8707655931444491223180) (lf 117660831432790) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980235) (lf 963870381587218472) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 1062958374113345606) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822230220957683957892) (lf 1335336) (lf 107764488110136) (lf 7822230220957683957892)) (node (lf 93089501971846011145191444) (lf 14362001448) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430134419) (lf 963869282075738164) (lf 14430134419) (lf 14430134419)) (node (lf 132507124990160) (lf 9002749773083725561864) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 101715094462601) (lf 878307490923020316) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719541) (lf 15033172040) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973401673) (lf 1135039055949430896) (lf 5973401673) (lf 5973401673)) (node (lf 139104664527037) (lf 7969876222341210996748) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1543577607) (lf 3309863) (lf 9076897043945958047764) (lf 1543577607)) (node (lf 127005875364007) (lf 107214598553654) (lf 127005875364007) (lf 127005875364007)) (node (lf 565315) (lf 7527046286976412385308) (lf 565315) (lf 565315)) (node (lf 123709958095056) (lf 118757658394656) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1171471) (lf 3424599) (lf 7969741127546529169444) (lf 1171471)) (node (lf 105015240155303) (lf 112160387203096) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724082829) (lf 116556688949288) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091621) (lf 1130534364192292972) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 87421443301511) (lf 13691543628) (lf 108864805060676) (lf 87421443301511)) (node (lf 9002857885867424645268) (lf 138550008840236) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510599237781) (lf 1135007169977581622) (lf 121510599237781) (lf 121510599237781)) (node (lf 8389566549) (lf 9076626821371245559816) (lf 8389566549) (lf 8389566549))) (node (node (lf 1269907) (lf 774708756708950046) (lf 1269907) (lf 1269907)) (node (lf 94905178124558540946620442) (lf 1032270) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778333) (lf 10402988040) (lf 778333) (lf 778333)) (node (lf 1024113) (lf 747675606019473422) (lf 1024113) (lf 1024113)))) (node (node (node (lf 11208417415) (lf 3522869) (lf 9076626829067826954262) (lf 11208417415)) (node (lf 3154485291) (lf 117660831105096) (lf 3154485291) (lf 3154485291)) (node (lf 117111747289221) (lf 1134993975837786142) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 1130512369261789222) (lf 1990891) (lf 1990891))) (node (node (lf 12013707411) (lf 3244397) (lf 7231916401692590342182) (lf 12013707411)) (node (lf 62125695688745) (lf 112160655638556) (lf 62125695688745) (lf 62125695688745)) (node (lf 8707854109071898083468) (lf 918828887084433452) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 6124958618387998687240) (lf 1957999) (lf 1957999))) (node (node (lf 7896026202252887867526) (lf 16912449603) (lf 8781713137456840015942) (lf 7896026202252887867526)) (node (lf 135802102669479) (lf 12080185396) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 1080969472141819968) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800663) (lf 135249057988616) (lf 8523800663) (lf 8523800663))) (node (node (lf 1302559) (lf 107212987940894) (lf 1302559) (lf 1302559)) (node (lf 9224227824150015983770) (lf 702645109585575960) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728715) (lf 16845471756) (lf 1728715) (lf 1728715)) (node (lf 3482023) (lf 96766553096206) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597579) (lf 3162391) (lf 6789077440436839301140) (lf 1597579)) (node (lf 53330676293657) (lf 963864884029186092) (lf 53330676293657) (lf 53330676293657)) (node (lf 1564735) (lf 7084369463003828371480) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 1130534357884059662) (lf 14832804045) (lf 14832804045))) (node (node (lf 80396297311661228071944203) (lf 3342661) (lf 936845484885409824) (lf 80396297311661228071944203)) (node (lf 130304007577771) (lf 138546787237955) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535120453641) (lf 94562832187432) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 891820483057057819) (lf 7986798663) (lf 7986798663))) (node (node (lf 86321931657349) (lf 3473791) (lf 107763951239216) (lf 86321931657349)) (node (lf 7717969971) (lf 131951999451166) (lf 7717969971) (lf 7717969971)) (node (lf 15034097868) (lf 963865983540903982) (lf 15034097868) (lf 15034097868)) (node (lf 62129856946257) (lf 738665108095631368) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 31338296188937) (lf 1080947480969371672) (lf 135255903092846) (lf 31338296188937)) (node (lf 31339772715033) (lf 112163071557696) (lf 31339772715033) (lf 31339772715033)) (node (lf 8191327264458147414166) (lf 112158642389068) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852466233) (lf 1071933684510359564) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 10000343173) (lf 3490079) (lf 107762072190996) (lf 10000343173)) (node (lf 125906229436549) (lf 98966986276916) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362543153) (lf 954846692342661144) (lf 4362543153) (lf 4362543153)) (node (lf 15101321431) (lf 10403102742) (lf 15101321431) (lf 15101321431))) (node (node (lf 95118293049483) (lf 3457359) (lf 1107994367903711264) (lf 95118293049483)) (node (lf 1433647) (lf 138549404876924) (lf 1433647) (lf 1433647)) (node (lf 59928551710733) (lf 112155286896680) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224444023324234301610) (lf 13959913552) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 30238650343447) (lf 11678277678) (lf 9076689898154307928120) (lf 30238650343447)) (node (lf 101716973740197) (lf 1032232) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610181) (lf 98964502806580) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507124760752) (lf 9002758780282980319240) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 119307280490633) (lf 918841536836894748) (lf 119307280490633) (lf 119307280490633)) (node (lf 864792845495992472) (lf 13690847308) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 5973385289) (lf 698140414741495816) (lf 5973385289) (lf 5973385289)) (node (lf 1139548160517701820) (lf 118756651761676) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 2617368583) (lf 3506477) (lf 891795194289324054) (lf 2617368583)) (node (lf 1035927981061849222) (lf 107215269249088) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1614019) (lf 819740898920677404) (lf 1614019) (lf 1614019)) (node (lf 827459) (lf 134150821412896) (lf 827459) (lf 827459))) (node (node (lf 9961448981879698046982) (lf 3359067) (lf 7969786163542802956324) (lf 9961448981879698046982)) (node (lf 131403384938639) (lf 123155503644696) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510062301381) (lf 7527055302971760164908) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104396091565) (lf 5460866824533992112136) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 118207768879239) (lf 14227767363) (lf 118760409858116) (lf 118207768879239)) (node (lf 65424633159703) (lf 105564793733166) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206597) (lf 1135007170112225334) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576213) (lf 7969885227341442498568) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 51129505521685) (lf 810734798842003486) (lf 51129505521685) (lf 51129505521685)) (node (lf 1548443) (lf 14228111444) (lf 1548443) (lf 1548443)) (node (lf 778315) (lf 698136016963354636) (lf 778315) (lf 778315)) (node (lf 8389402689) (lf 891790796242812942) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 1122313) (lf 3473719) (lf 8781587010278994346006) (lf 1122313)) (node (lf 15772000427) (lf 8456306755) (lf 15772000427) (lf 15772000427)) (node (lf 1026937276495052932) (lf 783713201815928862) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8929278100447367282850) (lf 1062940781927301158) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 9076590809066900946982) (lf 7748434236364146507923)) (node (lf 62126769446957) (lf 123155772080156) (lf 62126769446957) (lf 62126769446957)) (node (lf 61028331806735) (lf 94566456295468) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438324303) (lf 78074452492296) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 18143619768341) (lf 1597566) (lf 9002983999846767853648) (lf 18143619768341)) (node (lf 105015642742935) (lf 117659824472116) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215052822) (lf 1135019264605519944) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 135805995245751) (lf 5534689831825006821388) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 86441664369572614550798350) (lf 107214061027368) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4094074925) (lf 7526983234382605828120) (lf 4094074925) (lf 4094074925)) (node (lf 1663131) (lf 1107962482402443276) (lf 1663131) (lf 1663131)) (node (lf 3178761) (lf 9002839848374808018958) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p30621 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c2974c2ad053a0fda973c009002a4b962ae834902694b8e4758856a5c317c427652df8cee1c4296ec6770e31162e2c585870c014b6e161824e8b4b115c343853f08e5168e2d185ef0b494b6603d9222a5af172c96ac52f0b4149ae349855924d51c5e22f8716a5a71a7c2ba8488900f23ac403438d837249721c5c38b07c60e32968c03d0f15214e11382c1049e037c429881b91fe206a967c00d001205c2966c00902e51236230848ca59723e4410435780ea12421a9c35707b60d4a964c617258f18fc329520380f6480a962c58d09194b0e01e80910026033a960c179204a066c853417983320694814417582f200540ba52bf9e5e424413990a8a57b08a402382408ee30ed41d88c188edb03d409746f58ee219a43b646f18dea199c378485d91f621726b5c7590eb635aa95dc277059d4ae634b8248a56f155430052b58e8a1daa104c3df07b2190410452b3886a0e12958c0f502e54abe38485091166243445e52ad8866113a11bc22500660a4411b52ab81ea04d2954c0a101d54a9e05080e68f17028406747878f0e19c43c552a5886611428e7c1d5239e180294ec11b2539134621884d0924703ac13e80a10575196e61187c71849196632d85e50cb1222e49183d71126222a951c3652543247443ec90510f94a7e22f86930902188c2b191a4a53b188c8d2529b86f2167a0f9c1d303e54a663208652a52f07640e980cca52b02840745293845a09f40125291958e2b141088adea4e7016c939528f86ba0942946c43108954a2e00b867ea5131a8c243c459090d4a1e22c806709114a1619083f6a49f06e49275283809a04c2940c22b0d5219fa93fc05900b6441a93ec227030e0d7c042825124f71c543ff527981fa161c29d5265893e499293bc3df0c012f765ee8b850eae2df25eec7590eb62f7293ac08910932124938c90b100121b647f886c90d324244345265a4ca49c4044527388b2121c04488a124e324243ff526f802a006c074526d84f60b82466c905119949ae22f804308fd49a65d48b01041e2c7a933c67f0f5a1d2c300526588b2089c42788a104a21dec2444903841e2c1a3fac7f5120511c622b8470a4c724244505261a146425c1319090a4bf089411b525d80d6024a92dc193030e067c80f5259958e083c5694e219cb238a40c9817f1bae01ac71f4dbf9c4236fc0bf8dba9c43064c0c38e20a4ab1eb492a5257853e0fda92ac7470c0103563b387bc81a3034400580d482b310dc0ac4763839e109409f81fc83ff073c21480dd03fd1d7e3b1875f0cfd081e0ea820689a309ec18482e68997132c2ed84d0a4a715ec928d1ff10751efe3eb87c71b65115631287be82731eac3de87bf0e8a1a3433f41338266003409c44538452010434a8347048d026e22a83d908a5026604d80090131493e03580988fdf013423d47ed800e1fbc3f6524d8d7612e2925c0a509ae033a24ac0790929478618491e0904f2414413449588c2166c35584948abf08ac2af449388c2124a2afc37504bd154e2a9855f0c0148d61c19234a4930ca41fb5247a2161e64889524586420e1a921c04d026948be0e9922ea48303d40bb448f88c2123a91fc45f0452013c012523d8a5e180291dc68f09ce11e270ece1f1c3a180291cc697009e11f291bc90b109148d63a28788891f163c24744938b1e124a919c0f707ed02b60ec80ac85af0b5c16883f6a46302a4074522f8c020f840fa522d88c2123a915c461092148a635392278d5e0b8a911c461244548761ee82e6906f487441b52258fee20f2911c6af09214886356825e84c308ac13048338c3a20ca90fc41903e1487648c88eca43704ac08d802483e3188c0f852198d56485e2308494a42b1184909c6af092947f60e991fca42308ac357826091332264408c8ff1021483e2088450a3f7074c8fd48bb923222ea40ec8f9103923de47f88f6a41b1d143b448778c3213ba3fdc7fb10ed482e30d9209882e481e3d587bea40b242c44b52038d5e097a900c8f711fe2262469c91911a522fe41688ee8fef1fdc45f48db91e2236a8ffc7f511ad220646d88f1110147ce0e991f2a3fb189c8fdc40f03e5227644e88eb109947e620691d8a34f189c8d351f790e6241441751f38c5247ca8fac1d503b203a28f9c41d03e5243e4398905121d47c6352870ea3df09ec17151ed8cca1e128f5d0a90f3e431a8f4d0a9218e1e6486851e78ce219dc38751e58cca199c38749138ff2244a8f1c6a50f094786206844aa3bf0e3c8eec3eb05d5476e116822f07ed476613d82b8a3af12dc30051d58f56106c37487c0a3a701a404a800b01d12246448882d921a20b28e8c0e50411473e07e820690e3243443851cd88c6119430051cb863a0cea8e4c5af0a5615228e3c52b0af5471672885711c5d470e19091c184f6104c1fb51bf839a18540f251bd882a04848d251bb9762037458947fd8ffa234c2bd51b983e607bc20a813491e70c741b2415983aa056410347178d2611fa38ac909109d03be38a866f0e2d03b6076801301dd219e3fd88668fd71fac4798662a36f0b3c48f886391f6218a430c91910c146d607a8024a367075410451b18a5e15a2447c88f235f246441b51ad924220fe478883e922f246448b51ab8816112a8d4c4130569469e0e980c9106710640f947f98ff220ca0f8c1d3024607c28d2c1d303e1) (ReplayFast.packedGroup 6 0x60c0a551d18d5a48d2462c3bb08950a9615286b92721230e01a84c30a362314461920524c64742991c06126660b14991539781ea490a9cac32106994e4e141867e8ac7158c240539181460a1248cc6a512312266341809d006a0a3c05d889908e14e3e2a0846ea71b0afc189538b8c361ee29c4c06b25614e1e1b78176a70b10c422753838c2e159a9c0c61909d9047608e80fea6ff1a1c239537d886e082a9bdc2c1049d4de620791a4a6ef10cc1015375971605245da5331962e080c10292d307b210cc2f28bd1234a4cc2684cd1f029234229b9c06d01294dc65cb814917c54da65bd83a717414cc65d0821d15f14c5631381eea5e717c432952e580da2422969c64104094ade2b18716a4fb01bc916526597aa1f6c5d051df886a477a640c3a1075632028f5c4c308e14746238865d090d229e45392f690b3216494451b98d1e11f248cd1e70f05243632091b2817302740ee80310172088c4218812921718740f748a98c32195a42cc8a910b2093a484c2db120b1aa412e48ff8d42499207ed1cd01f923f602b927c90a7017c42948fb83a646e247cc6a5256d1a7e34d869e91eb47ac86748f188be4da2475c03d012123a6034809091cf070497248e58e424c52471c05925e5238622c92d29173019c9984179833e05e206ac7ab01a907960e681e48f6b1e943da4235844a08d2119c225046508e6112823883cf07340f341e9839a07a20f1c1cd03c511be22b846e8403073c10041fd839e07f2129c22704a5093e113824e912710e48e847c58f4e1f12441c893110521064498840906b224c41a4829912620a2443c8f1110d223647888b8908b22344224809911a20223f9c8eb0fe520564758814813f23ec04f48b791f622da456c8fb115921ce4828872910b243444247f1921a1fc2459c90d1165222648c888890f3246443c484391f2210a259c8ff0965231e47f88c6901f242c40747e992121fa23a1c8fd0e85198e47a86628bc723a42f148df91c6178a457c8e50bc5222646f85e2910f239c2f1488591c2178a259c8af09650f5e44383d6901722241eb47f1910a0f5a04fc80b013d001e3f880068fd31fa400347f38fe6001a9b7c6a300ce13f4243532183a64c829b6c6a709194cce0309332a5cf070497352c98b924b2297bc06725ed4c16250930486af11841ab52b984524ae211bc685046d49e62329278a513019c944524d88c6493222ac7ab08a907fe31d81fe8fdf117c3f751e188624782247c079091d48ee22f923a8abf01dc2af536b80f2124a419c1d3106503fe0eb80fe8e9f1eb43a74285845a0a1212ec22b04b9096e115825a8973118c25c41ed83a607b20f7c1d303dd07d60e981f4849308a412442478452091a121c22904850916114824484b308ac12c447b88be11ea240c45f09011afe3d786be8f7b1eac3de47bb8f561eea3dcc7ab0f710cae117832a8a77119429d424184520902102c1d50409082e0ea820a8407075410147c18f561f0223ec45f08f911e622f8478a44301dc9105309845a4c22908c07b242148e622f9238a3ab18948ea536989c611f29b3c3eb07ca0e1a9b2cb050ef22bc29b1c52f0b394d860a98024857b01b411582d904b90ade15b83dd05794d7e355922aa6bb01bc9adc6a724554c36347930ca6b30c5c8e08318a38710d48e14859911a21629abc5e70b394d5625b84f2a6a70db41fb534d80d64d329a8c04307194d3e0bb801b01d54d360bb800d01214d2e05480eaa693024400580eaa44308ac1c19220a67b08ac1bb86ad04b5097e115825f04ba0db416b48a1914224243ff8086a5ff08ac97f52c58d564b1296fc8ef1197243446548919122111207ed2550c0203f429d52b7a5be1e0a2b0c561256d11ce22b8472a427118403d9212a6131ae4984469f844e4ccc164869e900b015c9a488052679480e1159202a69300ac0cd808aa5b7089c96d53478aee235e2f188d7120a238a901c37524054d160528600a687102c22852ff8d5a4bfa9a0c77918594cfe44b808aa67b03cc0c2814ea617165c98545518aa2180299dc61f0ad11246230806f09214ce60218094902f242440b5315851e1a0c262931490d321a4181533781e24c6615f8302a5f306ec98c4305844e0c12427c84f12121ffc04248218ab64be2402c82111f22012979c22704d64bca99ac7450f054cce34d8503090d4cc61ad92f6a65f06fc994532d8456480a995c1b1012d4ca601f8090811f019c047532782fa0262992c6410cad11fe22f847ea647038440d88a4a643188c0f7531f87d60b8298ec03d01290c16127830510d321a4427531b87ba0b8240fc909103d4c3622f930ca63316441bc8174a62f0d242ae876e811f12244538227011d4c5635986caa62703cc0a753118ce619d4012530f86de0fda971c2bf01d5229e97188a6a61b0124275847c89d313a426d8600a617164c300530985a60a7c0538284a60f05840e4530580b61222981c74907ed4c062f88656a51f169444b8086811f1a84947408d8d6a1bba000c08d0002023a97fc37704bd4bf635a8712a5f3117c97c52fb905a20e2938c28307ed225e938889684a3089c350835f04a14be6026847ea5ef089c3518250a5eb08ac12f52f38582093a978c2bf01e11a7e45392e3049d122622c869f0ade1222977c1c301314bb600480190d26156423f52eb8ab6)) (q (ReplayFast.packedGroup 6 0x34765dc8c69861a2d8262ccb4918b251245db82ed165e31a4207862923e6469405793f3299604040908b8b0d8252745bb4d198776026a62ccc5918d2364c3e38d9498d31f443ec8d9a98bf1ab412d4c59969231646c887d11b31316620888c5039e026ca45845107220ef420f8d19296e31a462c8c5f07fe0c743d382770ef20f5c43e87d128860d8a68cc09b077a1044a4588c50c5247cc8d294cb015e04043608d190fa2347469f8d5929aa332a68ccd391a32355466294d585de5272a69c6c1299553462188312a99f10449f954cd881e4fcaa65c411240d532631f863d085a0b3c4328863107e247c10087c502761dcc32a94c78bce1682a51c63d085a1df4a5154c588160ef422754c380e60962a60c0b5052d52fe24a9215070d52f684281f9201d52ee2e78658a97321cc19c54b798b6084469c54b587fe08c41d5833c98b334641088c58a9671a441224c6998d208446ca4867859e219c2844915880a502c3ae8835122a5212a58c7bd240e4fa634693e90ddd3fe606e8ff8a8a35144a57c7cf17791d2e3a5853aa8ef1f5c6cd5451962651dca2854ad8f8e30aaa55d2a10f89528e0a491ad8f8a46b410054779626528c5dc947729532eeca53c7c7177952963848bbca8ef103ca458b610c3a2ec406e80ed234a1ef49039477177a1cbc808c7092021528e5db821515a95286a4b82cea93f01dc12c549d87fe0c741c98231066e51fc14c549b8d22090aa28cad5041a2bd2405c24d084a073c1eb880b10fa218ca28549990fa0f5aa4bc83f10c9525620593f2921f243c19c4913a90a244c0f448c18c2e2302a49c31d072e0ce2a48c40f089d523e42f87f903d1523634a86910f81522e218830d08a152262de8548a90f1434a3c54858d9218443da5483883a481aa40c41d03e151fe439885aa8fb12c4266547b8a5616bc2bd54798c7e195aa3bc6570cb218fca3ac55d0ba51fee3fd8906a8e7095495946d18db61b4433f48c5885e2312a1ed43d162551c63e38c8ca8df0ef404d546d861e026aa19c41b286551ae2f884f2a8d31a3c23f54678ff62342a32c801010d518e30e8833234a011405f81150049518643e883aa8bf173432c545d8d2611f2a2dc07305cd50f6a1e8b9d041e085c57a8bb7083218743f18bb9286251663ed8bbaa8af099c87d54558f9e3592a29c83511a151461b081f90595513e31d80dd04015136159944b8d22091aa1ed43d177951265db821115e9511e8f98629055e481aa0bc40d0612505aa22c52f0b3d50f6a1e87d1176d510e1268cc498bf35541088c5ea88309341b1543d8f9e50f4a1fc7c71775355e3e38d569aa71de46a94d579aae34f46c68d890ef205243ad9088a87b103430d92070dbe2ee2a1dc63f0b9a1952a1cc4b10a114bce97984f2a86f148432c54358eae1d6469a54338c3650c636f92069c870d2437a4ddb9bb6061c721542f8a42195aa16d2250a1150ae217845082b319040ac5429863a093440582cd90c60b32445c7a70efa0c7444554278d4a1e0aa12c6ab0919508e08381e4a8434bec0f2541f88960f9415a541d825a4692a0dc7c71b2d221e4438920a83323342a2488b91161f12a0bc43108a1505621882e6a82718749bc54118ace503e2f78654918318fc460540da782131aa05c3ff0c1602d4a04c10f03d1501e30b86549183172432a486790ce2302a02c4cd280722dc418540191b6248263ac6ab0921314634a8242981b3144606820d18e9325e80590c703f2420264acc950f8e325a9ffc4b90c01244648888b709994ff64168824a35710bc1db91aaa7f7012c12053f98c3a47ea9fbc61d03e54fd603c922ca7e710bc1dd844ea7e310d49a982eaa7df1a2c42141b183624ac29f6cad9159a037456351b580e246d293ad275108524160398904a7d70114067533f80ea4d6a2d2c02f034a4cfc2d2537f8a864dfa2abc0730aad4fa633b876e865f00ac25393ac84670cbc11953c98d2e4f22424c2710d120cd4042884904714f9e32191b2a7cb002412353e38e920caa9f0c25d23864bd29efc8d50aed4f76024847aa7b71a5c0278480a7b32f2c5e487cd173d4f5e33b86670edd4f560148088a7a700a402a8088a7a303d41a28134a79f163c90a53cd80960d2c40653cb868e091a9e4c04f08fd16262c485830c014f1e1ac932ca78b156c3f753c38d2e23c295bc04d256d23c602488f0a78322dc457414f829e15b490b52db8d3a4b6a9dfc345048d4ee634e8029277147ae34591eaa76f1a6c01493b68d7f12d435f53bd86420e229ddc61b240d4ee6164808924f749ec12753b789f649ca9dac6af04b94ece14d83f691431a6c02d802909f62284243533380aa2284999523580820252421c0330516497a40bc0410719205691a8846901b1a54123465f8bca1682110c6652455037e20991d880bb07e404e828b0066017411280f303ba02dc4068813102a205c3f48843109a037c32f822105ea497a9d8c5ef0ca54ebe0ee8aeaa75b150423953ab8d2e091a9d4c3e505714e9e4088006a74b07e458a53a38d2e09129d0c2a904894e7e03581b701214e760379338a73706fc04c539980de02529c7c069012913de43d836489e313c42f484f690b31a8c03382c309f62162971c039271d48d638a92e3049d241616f86a904c1155e16f89048a7314e43a680fe8aa3155c2a8414b81e6) (ReplayFast.packedGroup 6 0x1a9c354927f1cf602243ff91f526214bc635a872f0d224bc43764d9580963652988c71511c6385a978c22907be17b44ec824300221d943de4cdf8d6a09ac13882751cf639b474d822b0d521a444ec8cdf002219fa913c3f107be0acc7588ebd83aa3ade1fc8e589d6307640eb923f26b63abe6eb8ea99d46126c7594ea7816a2d0273fc3f107ce07640ea80f1244e0d5a046c68f011939be2708e2d8ab211e2712c2bf1415374e04e850326451db6026876c811b13840464dbb8d6a4a02677c1d703aa163c0b94c7d8d1e315e270847c943309b40d2808a927b075c0ec9310816f02dc74648e58d2a51f244cc4c3169501760bf805c816f02dc763484b80ae06040424811813a02ea05bc0b707be0fc415c893d102237cc14785ff0bda212c23384c509ea075463e81d318ae0f7c1f38dc3041e1144677484b87be0fc415c893d016e20446f9828f03a6374c0268dbb275e370a408cdf3051e074c021803f102238949d78e4c902317b42ff804309ea0a3c50c40b79be6239449e8e01016e08de8fa8e16816f016c22c828f004e027444c8ea3009e01347368e29044a09c411b8847109621343f48811100e02dc08180849133126c44c4e01a6b63aca6fccdf91d5e12a47584df9893e128475e4db983b2075416f80f09133131444c4cdf87da17ec97f8cde9a03077472c4cdfa8fa1d3a51ac0e905cd21ae91b886a943313145a548e587e20f9c4728a17a3ea0b9a47bc375259d239651a8e6d19be23941388dd691cb286451a8ecb142e1c8411b884b11ee21b468088e503b207546fc8a17127a01340ec81d501e20f7c1f882b903a6380457581dd1c05286666f8a351d96285c6f38db904e2286264dc05703024c4a50cc3df07e20ae40ec81d51432326a66fcdf30bda17fc49e804309ea0f7c1f882b9146a285c66f4df981ce382a680c2c50605337e0218b4b098a3a8a51ac93d07be0fc415c85ff03ae074c2f681d9247e012c27a8a351d5237ec71684c5051e315c0ee8e5c946b17b42ff81d903ae48fc27a83df07e20ae46f9828f1d46131466f8d030e12340250ec2c304d6326a50dc58d0711286616280f11bbd285e50b94ed1bf1285e145828f1cdd283650682c505823a02506c5ff0bea17b42fd8e0505863872505c1d903aa03c249ec93d1d1927660eb81d9141524f650683df07e20ae449e81d703b22764146828f1bce08a4012828f03b2075c1468de7247e17b42ff84f51bd20fc41f391f505c2377c50b82c10d9228a250bcde907e20f7c1f385ed05c2377c16092071469282e12282290cd600924ecc3df07e20ae449e8a0d1cfe17b42ff84f523ea0fc40eb83e703b207541708a0b13b2009450d89d71d4e285a4ecc1d5143a28644ec8ea781ba382c2628dde9cff0f7c1f882b903ae076422f89390049386e73682631cf528360eb81d91bf2283401282291cde0a2c1ef83f1057224e2506c3df07e20ae449e8e7f1bf207640ea845f08c23a9c75b80350d46019c70d8e6f05161a2c131925f141a211a70dc66b0489283638a937b049e4bc470d493d83ae076411580250cd628346fc893d048a39ba49ec28b12792836506828d127928363358a0d051e24f2506c2451bcd282e0eb81d9141a282c01254ed851a379a06ac621082e0352a3ec34704851b6605a81e68d9f1b3c36c867ea807144430380b503ce500ca3e54eb8c4602a4050860107c207caa74d1f3008a35920b5c16502d600926cac34b1b29539e22f846309d951f6303947ca9cb1b5c366867e8ecb1d843b2867ea9c710dc321816d040d538633886650edd537e321815b040953763bb84850aee141c3fb88d8a9b7190c0ad8206a9b31b7427a54d78d264adc23f94c9818e07d214cc5f70be2168214ac299079e0a52a5bcaf304222c42a52d15d1eca126c8b5408d8e5e023294ec6710ce619d43b7929d0049521635b84b8a90714ac2d885489223184448894849acb18a46b2544387fa0bc4a21547b8c52516620e87bca8a318a4a414d958d2a092225ec6291b290ba62f084bd0a8d0b9617483e505c95126177944384ee0a5aa1ec6dd09d90fe61fc9429a2062e729bac52b111146ee30e8656a2071f4c5de50118eee51ea7ffc61d237936560908d65883a469269cc41d23e6139422a4c6982924222432d45910c9316631f85cd0ca521966b187c71ac90fe6589943d28a252bc62c886507f210442058bb918d20e441dd8bbb165e2ddc69c87590cb214745a48b8b175e08c418e890f290934e62e785cd037634e268ec7590eb63622634cb13287a5144a5788651772316404d8b2f08162ddc634830d075634742e78d9517793476432841108161bd458994af1772026c5dd943518d20c345d880ed01ba3ffa432d451295e40441de8b2f10ca347404d4865857e5144a1e8b13295e316480883bd10ca17349f98b8b0f0e09345de9375176a1ddc1d09077293e440a432d45110ca4fcc5c54865a8a240441de809b06b250f4176886504ee2d22432c24d162610a48dd82cb2852219441f8b13177a4dd431e8200a8532c4ca1e9451295e31645de94c9294a2ec28dbc87910dd4046a578bb9287a2c4ca2881cf29164fcc5de87a7085a2d845d8870916922cbc5bb8b8b04ee0bbc1ff94289b2b2c4c32c8733176203b46c8c0dd2021355e38491b70f89355621882e29a731bd43c38d571779))) (q (q (ReplayFast.packedGroup 6 0x6f422589508a2f126476141b19be6000404691f51c2e02dc39783f103ae0f9c0ec81d51cb2145c0ee8e29007e24f401292fd13aa0b840fc820d25ea38fc4c481610361145e6f980011d1a0fc40eb83df03a607644d4802500820acc736828b1891124e6f980011d1a02dc24991f51d963a341f883e705ce385c1628ecb1be6000474683f107be282c9da825d1c2e3acc49e850300820acc736828b19c1124e7658ea307e2075c1f385ed0bf6076473d82e30586124c70d82690d2201041238e9b004a114c1a28ecf0ad638a42a18a2c8927075c0e981d9189627fc012803f1cb20c0e0ee8e28811b3afc04685ff0bda0004115846f09de0c0c2ab8e8d1be60fc40eb83df03b23a8c261849308c2009402082b31cda0a2c5a544939c2e3acc27e8bbe86073afc000808d07e20f9c0ec81d50926010449e830289273a34000808d092617fc2f6822b08de13bc1f883df056637cc44c8ea289270a1c05884931be50c0e51a825c811b47d4746824f1d1a0c0c1f383f105c20f7c046884689270a2c736446f83ae076422f804300490c0e1f383f105c202347468de91bbe379c13182c1164d08de24b8ea284672ebc57a80b51691053e5748b31016a2c92046c08d00023a342ff83f103ae0f9c2f681d9045248fc02084ef004a053c8fa82e1046608dc127ce7b0582385a11bca291456130c27e8e0a846737a46ef84fd058228aa0a7c46100020f7c0e983e703aa37ac75084c3137e27b472881dd041a083c713899b14ba06f4225410383ae07644fc89fb004902c602089d8811b47d473c8ded00023a341f881d707be0f9c0ec82e11c2a0b044a1893f004a0104159884321d50006746808d000202c2059c72709f6146a058c5ff03ae074c2f681d903aa37cc6eb8ebf1d6600a424f845900b602cc0a7828b1cda08a491f84ef1d4631945368a71016200940258e29044a2004044808704d609d40be81811cf6040c74d4225a40a1fb4082846e829f37cc6eb8ebf1d6602cc02d849f005217fc0eb81d30bda07640a78e6d045248fc2778ea318ca33dc5388025009608ec7148d33020e043c043889708dd053e059805b093e00a413880891002203c40882368167016c24f802903ae07640ea84c31d4648fc73682710516022493a88030cba21b493984fd0a264cdc70b4001811a3a3405b83f103ae0f7c0ec8461016608ac01280271be6375c75f82251d961c9c127868f247e01341598e6d1c5209c4145814f0976124c28b8ec3033600044008803246e21b411983031d360afc908835906ea0ddc71f8ed30ae6201228bc1d903ae11841158025009a38a49e78e3f242a11e40c085cb181d124e25d81d903ae11841158025009a38a491f8e6d07be0fb42548517242a11e476185590b923b3c1aa833519cd053e6f981d903ae48fc736828b04e211841158025009a38a475f8027029e12a476193cf1c7e124c425414f9be607640eb923f1cda0a2c1388461045600940268e29004e053c71f93cf1d86066c00084939002203c68080bc829f1abc0a7884b06b2200c130886d2631093e746808d1d7e375c6f981d903ae1184059822b004a009c3578ea3094a093c736804b1c52124c71f93c7029d124e0ec81d708c208ac01280271be63afc1278e6d009638a426184a50d5e480c74d827503320004400920525c6124c761414f80ae03cc0c080870ffe207c0a742259d1a02346eb8ebf1be607640eb8461016608ac01280270bfe074c2f6822509de3a8c261824f1cda012c7148d0115ed093e252824f1099089605b86b51be607640eb8461016608ac01286af1d1a0fc41ef85ed0d1e48fc94082b31cda0894145884f0de604e423083ed0bf61d3c3af8478909f01347148dd71be6009c0e984bb08ee4cfc70b8b4f15d624ec02a809d102204149d348498f8e33f23f4c059109e4b6a127c89d23d502ce0468e8d07e2075c1ef81d91be6375c75f8e7b04d602cc751923f056639b41458b248167016413580290986129404488010ffe481438a84710cba238c1278e251c2d0236746808d1be63b2c6eb80b30fd2488c73d826b00b24b6c4289237245624f4026804b1d46213473647e981663a346f9808d1d960fc40eb83df07ce076473f82e71c2e0b143f4923f108f0acc736884385162d023f4ce8d1bae02cc1f8808d07ce39fc17387e91be6385c7658e291d46210c9118e7a9087115c04e80550052089c9dc92db094e214476187ed091e03cc71f47e984d64ed473d40b3811a0fc41f38eb3142e02ca34dc1d703a6012c1a281c1025d1a2613a8e9a820723dc71f40b39bae02347658df31d1a1a6c11580b31d46126c6e98a0b1c2d02ce7468df3016e0fc40eb83df03b2075422f868f247e138401282b3009a02cc7168ec30942374c0788e16816738a4736828b04e2089402d845900520f7c0e983ed1d9e0d5434483351092210c6728c550206211c05987e88d370234765869b1bae016c7468df300520fc40eb83df03b239ec13582c3049e215c403808909363a8c91f82b31cda0a2c50e4e4d9d32126c74b4db99c9a126c7284cdf99be36e45a382f3175136e617882f916a9337e5a08b6d05fe2d7a426c27127dd023605b9227011a3a346f98dd71d4600a466f8eb11cda4fbc345884d100e380493a93d300b2385c6dc8e7a9c03126c7004eb19bae337c75892f10d32) (ReplayFast.packedGroup 6 0x4cb4434410388de266c0dd8e5910d21abc4d6810293373b2c70b8ebf13363962622c46f00f601dc434c1d51c2e3acc75f8e5910d238fa423c04d108d266e27f899a88df11bc6eb4a6d8d520b6c97e439987323a6a181c3031cb1285e50b827304da398a50bce7504ce39aa237ce7b04ce39b2181c899060607541fc8735010611bc63e804f142d11be0ea83f90e6a0fc41f38ea325b239ec1338e6d14160aac00483131c0247d4175430383aa0fe439a846f060622640418ea9142f0f7c2f683ed18fa13843478e2d009a11e429383550b9e1ef45678ae30eb23b3a44cc05d1bad0c0e39a805d0d22282c155804f0096011c12183191bae074c0418e4d077a37cc1818ac488df1cd41ef83e707220af4155844f06310e661368e7a857b0174058cdd704e639b202ec3df07ce0fb40ea805d1cb202c4536839907f22264036846f265e0d3415e86ad013231140dc83891902385c0fc8e3e857b0f7c0588a6d07da017444c806d1cb207541fc846f265e0d34972839907ce0af497a8a17089e3b2c70b8eb30a064da211bc2371d7d285e03683e707da285c90a446f845601b42379223016d31260b081c691330e640588a6d113131160ec81d505b2039a50bc58f14350e6602e8e9a8163396402e83f107ce07540588a1700d201b417083991c6e3a147048e7503f20b045854399942e01741f683e7016201b41c280691cb20f7c2258c45189207540fc8b1107322c3a624ce0504d2381a514c6910562091250bd31d000102c672c81d703b201ac000803d0162285c115802508c249740dc8a28988b38cc13482651c6a29b471848999cda099473d405d8bea17ec0ea8099038606dc44c805d04564bfc23785a1242a02dc75b44e589ca4a5a02ec89900ba02640e181bd07e20f9c2f685fb1d8631142b38ea323ea4d6c1758ecb1cf638a470b82c90a822d9a622c899267128a60ea809507f2010c05b405d813239640e181d507f202dc02e8eb31d86127475f4899813206dc0e181d500de39641fc8899145238ec71e849d1c7128a6034806f113228a2610c2c90a06342463f40b1856202c2607c1d303aa300657c820d162d08de11b8eb294db0104505484f9caa039c4274a35a4b22b12516c1d503a64a42046c1d703b20232514c1d51d7e396470b88691d6528762ba8d1e942f386c7464a0b855652ca47ec69527951a8635088fc93ff09941ad8c6e93f70cd44f6caef168602d45bc49d98d2638b24eac3f107be074c0ec80cd01a2011c15a49cb8936121a4dfc5590edd213616c884c935f01dc1ba8258935b173424649a9927a48aa4cdc1d303aa238c6318c4504262fe2471c8e31912083461048e38432083c600484d83b2075403980f0829f053c39a88e28207074c0ea884d03a607540814989963a083457f48f780d247d2471c5f50bda195c44ec1b1174e145e3e98bec83631f443f28bac829f06c40a785168aaf05243be8e448a2f0fc41f3800100e60b8c2ab41b1829e0fc41f385170e6a0b9c70b8e8d1d9606c472c489980ba01bc04c81c3016d213e0e98e031bc6397427f884e90db037457c47df80f64ed228bc5170fbe0c2c70b814f10da37b46fd84ff17421f4c5eb486d829e3afc4368ecb09fe4992436c1d30dba213c27f8eca909f2be45a680b5177d200e59f8b3d0f9a2cb23efc3110dbe194c93287df01ba385a3efc1d516421a6e58887cd1645194e5af884f16e1145e0a783f107ce0004173851700ee01ec99e88030ca61a6c3ef8b5f16e20bec5a086df109f1f345b747df8bfe17d42f685fb03aa0bd45888bad01ba1c2470e469b96ca0bd45d046538bea17ec2d38e071d163a4471a8e871d2a13fc2ba8bce8a2f0fc40a783e705ce00043298dd71006145c7038e8b1d2239c427f82c916c9145e1358a0d1c0a3a0428b8e788ca700042fa85ed0132070c32987de829f053c427872f0e62201400085f50bda075432b87df1bae210c03b807b1cb21a6c7038e351d163a1c434c1f909fa2c5a34dc2711c2e38fc75f8eb31cda07e427e869b2661213e39880010e5e17d42f685fb03aa194440287df1bae210c03b807b0b3e37e41fc8bb5238a395a3efc1d503a60fc41f3806d05c21f7c72c884d909a2b9c10b8afe909b08741078b1c8fbf07540e98b1115e62d7c5d38ba104220374701414f8e62000403980691bae210c0e987df0dbe1b740a78df28fbf1cc4000807300d2375c421872f0bea17b432b8b2d167a1f7c59c484783ae074c97548439cf609ac746480587be0f9c4028b3908a21f9459648058bea17b432b480383aa2c1c2ff83f10bea0f9c2f685fb05ce2ccc59380dd1c0e385470e8a0d09f601ec708475f893e4eda32ec2c310d24b6a2abc1d501d9146e1c2826906b6328a28bc4ff16c9124e0e981d5125e24d410789508363110c1628b5e820752dc5d340b79d46145c759408d8cd619b4012405d8d1e010c62b400180020234237805c811b37cc74683f107be08a4007822b056639b470d828b020501766f9808d00023a3405b83f103ae0f7c0e981d909261cbc8fa8e170362396428d8557056639b402e828b1c5226b401f80248aaf0fc40eb81d307ce07643488041048e24f401289cb05ee0c044d789b705c246ac97a405d9c3639b4354826f00ba3a6c2af8e3e8a371cbc0eb83df07ce07640ee8e29007e00944b980910602)) (q (ReplayFast.packedGroup 6 0xfda71cc20700e246ca71bc09111d600fc0f64e35a1263f6416490a49897188c6254e339c6609cc136908a9c673c841328f1e9c63425c1368f2e9b471c246d14da58dfa3692716c879105538a60068176847b1b6c11e4e27818a0aca712c5b1238d386e09f836490a7188c4294e178c7a1d8a70acc5f2422096403b85a29c230f9415d42cb81ae0b2a089c6dd08a904460dd82068007044c00181109c171794a354e0982ae4d82684c0c91a11381e0eb83232381372e0728dca9c0b04a4a644e0190ba20c26fdd2a700121e2a6fcd1b3014233826f6c76906a11b2e90086ca9bd7046409480249bd3007c0744de782d6081a6efc4b719c1374e0a281a89ba30fac1ee83f119ed372e07180249b8f045c0124d73840e473c0bb4d1f83fe10a4a504d098c4e07d2677c2e319de0b9a680d1a527d607ca67bd1db27260fda677c07325e9339e0f991a5008a1e2a192c32507ed339633486650f113116622835499c3081c8d9807101d5328e209833f2765322602484809903006c0bb4c6f867e0fda429c12d03e91afe311885284ff09fc35f4c6b8832032415c4c65886e0fda631c7db1ae5315e02393a0942f105450b4c55829218dc0fe4c4b882604b406481f4988b0fac15d488d856e0aec13d831690bf223442f4c0f882a469211ec413061608f413d82b48e171c2c386867e9187125c46149638c4a258a2edc1d329d50ba62ed82e8959f1014a014a1980b22862541c6052911206e349881a909700ac4254a6d8c4a5362516c41b288d28a620094229143127c4504033806647aa3d4c03927591d0e07d938680bf017c9bd41d18f521d0a04fc1d1013d12ce22d84b28db3101436c41e78812079a50ec03926fd285e311941c941b16448e848e188c24b12032c06511c1282e219890c91270754449474f881e07c2273c69109cd0d061a0874e8ac71a4c2b149cb809e4e8a4d4c4112775266e02792b892c71eac27084d324ee481a4a5c43329b51b6630986d89123184c44886d8913719042e78654913348e498682b290d307cca7480ce90a746940f980a12435213e09581f4909b1834084840903c9207e30c851d0ca1206e23c862729ad164e3558593242d206620c94629023494c0fe480f8c6e05040fe4805a3660fe20f3c61503cd1fa6374845489cf011c158824886d31364273860086cf0da41e983668e9f03dc9f14563809a158a389ceff1fee09ac7f9469f9dee098c77a468b9fd63fbc1338ef881c3075c0ec80e08d131a9c3874557841a085457f44e58d1e39ba127c009245508de0ea893512c6252c2ab897e80bb017411b806f0cc226a202ec05d1bad08de02e802d1d8e3a346eb8eb30cc208dc2728e59000237cc036806900d639ec70b8e3f0d4602740fc8852846f3acc02e8dd71d1a3b1c1f883e71d7e08dc03680691c2e0b8412784fd16c908de0ea8001261a08dc75b4661801200f4000455f80ce1a7a01dc03b0d16497a1ccc07523e90cbe0399294844b00649454085810a2b3c0848aee810b043c0858ac480bb3af402e8ec7261a3a340168ea3094a3afc27284a71d86126c759802f07e20f9c00480451c0238a47658e7f1c2e0b9c02a8225010a1fa43ff8e7b103e1abc90a921126d615b41ac93131c7d08960be818119de38fa070c229008e009202ecec7000201740048eb301c200b459740e181c2127c75f40e1893631f4751405d9d1a00041f3807507e201ec170802d00ba283459340bb89c248e202ec3e7000201d41f8807b05c200b476386b50d4e1c4c3978804805b3b1c016889910860c0c043800100f622641818691010e00040048245050e08941238347068a210c039807700a60fc42fa83e70bf63a347598e291be638fc70b802b030202ec070805d05ce3b2c2d38ed3058a287205dc09d1d661a441ef85ed0a0613f47658ebf0d6a1cbc3de86eb0976138405d8ea9101e5192181ce8d04e239b2070c6b507da17ec42186a9044a157c74682711d66385c71f8e6d08b2016c3488087000237cc00c8009005202749408247048a0d141a382871c521d3c079933d057e038440c881b101e1fb445288110cc2272c25d92391d4508963448e8c810f011c514405d87e20f9c99e945b25fd015e0278a0a805b3b1c081805d044a00b43488a0b0556012c023947d004e013c121832d1bae3b0c7148df31d9e3a8c0cd85410d0e0cbc44d881d1a02044a016c05d1bae040c112805d08de0c0c71f8ec300ae01ec75984a100e6385c736802d031e4ccc765873114d9015e081822500ba11bc1818e3f1cda00b4761818f00ae17d42fd92ff1da6168442687ff010e12841cc484da4c64c141ccd2151d650c0e0eb85f50bf6075403b922106ea480c2ce817a816302c474d422582063b0c3d08e9a8207017408182bd109a089215ec3991bad089618182bd1416013c02380270012012c081805d1212375c7658ebf1c2e13fc2ff85ed09de074c02a8e9b1be63a8c714809d0986115c2528199150631ac043822510010af608182bd1d35053e50b8dc71b9609946e8410386060174081805d0bfe075c1ef85f50bda07640ea869114160aac025804728fa0024027824309de195c3de86f10e62053c18683b7077a05c44278dbf1459040e2fa85ed08de213462289090cae040c7658e171d7e396451684ff181d040e237884d188a242408181bb0776) (ReplayFast.packedGroup 6 0x2cf43e38b3ea9131abc33f5483a39e07ca644c4eb191151f61339108a8cb447c24d9120a8c750247b4510ba2163da29ddd3bb0ad5518620b87c0a8b70f8c1ec834ea8af006c00680cea88f03e409854038452500aa11c6290f815076a0e8e8ea51b102c9464853882a214a2abc6450aad0476299811c98cb0754632541fa7920aa4278541d9bb209d474e50fb9bd6469271fce3f21f51a76161869ca813457c24d916ea80708b415a53fd8d221bca9f7d23908f21fbc3498352a7c718a48f980a110d1442e135910a8d3b1a7418253cba79611ea9e9c77b210531160278c448aaf155c563821b15cd155e2ab821115894f3e591821515c91d9620b87650f814f2e20a8129009207b286fd0df21f2099c7a24e3f9c7e3cf41348f52a78f189427650d78dae1b742404f33a1ae3cec1318f32a1af09c413590d686470c8c58453bba4720d4a191cae70db22c5208ec3230239371e0228dc6a7731a3c23c4c898d1e32229dbc3e307b20d5261ec5c518794ed60379234a76720dc0fe4c3d8b6616f461e4c6f80824e3a1a1c34318dd44069d9910104ca09cc79e5101a202099c7a953b3a1ca43641368f34a74f43b47b48267221531162098049009a31129c3d3a7162143ee87d8f4704da446a9bfd217213319c429d4217a96e087410b8ae6993b4e1c64e4ea9858a0b0484c4c9d96be4dfc7548c9ca21b0b14160910ca24f0b2489353af8ce219943b453ad96162c4417a8b06a74f2c241788b0aa747108ca204ea985de2cb210fc3af042a087c58843af958e085c569439b875e0e6c5954ded86a21d147548deca70f4e1c5a082fb164d4e861ce8ad0a7270e8c5c44c8180263202488c6c9080e24429c3c2f105ea2c929bfc2ef168d04de00a8009026d4dee31b814904014da633d866b0edd4d9e8db833aa6c33ec40ee903aa66f0e4422752279396526c95e84f09e4317b4a69802c834f0c741068107244e3c8413381a6a44f0c74200820d020e385c91383369e4310b4106813f1e410f360d48823104a21e44168365079a39aa693c75b1a4d4cce2dd81411d6e203a790cf211c2d4cc695e93fb03d90db61fb836d05c136aea3f83368f6b10943da4d438d2a1daa6a0cd411b56350a6a0c7591a814c8e31181f2a63301c40b9437d818a047c0f6432b86fa0caa6b8c00b1ae14a86005800901d10cae07d874d0655494e2129252829b109c3be814d25425102989c4010c1e502297ec627023e4bf2988c31d072618f4215877d02925104a3082009bcf190c6f34d0988323422427c623083203144275305884e05326a0c7571a814bfea68844e98a33144a4d87ba834f109c31e813f034e07f27c9cf93257a423297ec0c703dd4bc6024878aa4cf1aac9334ddf8be2377a975d2eb1c2d1ed641d887d0f694bae41d887d0ef21ed2972c27707fe1fc270dc40f254931ae3708c6a8f6b0c741ca8e1a8807100c3da52e38ce24b7296dc87106754b16005801b02694ae66b294e90269488e20d83f6a42b1a443754d278802349c93a4ef7872a0d926d5c75b1b55374e2dd8dd29b6b47dc5144db18dbe48543dd4da5863a0ce26d1c427029a1df40a292a286d7109ca55836a8fd3536c3c3415188361fa20a6c6351ded00160a88005029934866908da51a51349e08792229a43368c69386f91a41368e37d8da28f7f1efc6da87cf1b6139e62d48e78a38f1b743dc43d7a9720f5a536c45f08c6471c53652a78e8a1e1294bc25705d54a460878db38eb60cea6d2cda51b653a1e21b8e86a5171d14a708784a4ff10442274eb19d6220ba168c2d126cd49de4388338a4eb1004307810f03c931562128c54a4e719943b55271809e4eaa92ec82f10e60cda92cc015025d494e0a4863706ca51840fe523d861a4a32913c8731075488e8fb833aa443003400a8090a42b0ae415a880d808e2032908c4171cde113a6d7c58b2141356e6d78d5b1ab936be3bc877b1b5d480e218830d241d480620b81129c53473c71480cea3d7002409851d1809a0d32197c2e7065e0b8a8e7c0130012033a8e3c01f0022032a8e2c63d085a07f28e0c40b291546fe2059093876e113a845c40b27093fde21894c49fdf01dc1724feb845a08ac1714f21a8c20d8278fc34d1d52091277cc6910dd93bde3be87c49deb1ebc9384ecb82d2058c01243258f5a0c926d4c6a925e9187e30f923c9ae300240754c6398c635c23f5c5c31b511d4e3a987ea9c0b189c20a8e0498c71f1c6314ebf8e8a47b43b44ebd8a6e180275bc83b1d63209c0d44ea9869a1a541a84c65864231926b8cd710fa636d2750c2771d013a6e0808d649c7718dc2d88e3a9aaf18e46ab41a79076209c0d3492192421f1274cc03f0261380670082969d2f01c40b84e958c86082a748c43329890b3e21586fb059d3a3621991b29d17187c2764e878c8605b41054e858d561e12740c6fd1a3d39fe3bd852b0b5e05242bd4e7b8bf217ac2b34e319c6242a273cc13b035139d6465854890231dec2958637102139c69fe81ae9cd7183c7354e6f9aca0d24a3d4e6da1c2515c7a34e6b82120792731c2a9069905760ae94729caf1b7ca0f42a388260cfc1514e278212520a11dc4130476389a72ac6730cf21c3a726c6a90e2139161f1844e9c7f09d41359100835b06b441d4e3d881246fa71dc52b1021356e3bb8d5a835b209c0d642a38546)))) (q (q (q (ReplayFast.packedGroup 6 0x1a043328691078a1e0c1bb856d01323a946ec8ec91cfa00bc363928704d6228c7479205055211c42628df69313488409a414b8d2a052a40ec43f1975204e00285f307d25074388c8171a15155e3d782db1c99146e02593be89df301c3c68df289db06fc04b414b8f5a1eac9e6814a87eb332c3e38cc8829739ec3b440bd9ca6371424d8e4e805717f42f584ef010e13b2002c00507ea00ec6ec8eb5139649c491c93c90942127c143832d097614f47628ec12786156c6fb8e2b0056000e72d81dd032602f4001881d1025014e2ab898915bd00161fa8eb5000a49c491a806900d601b402980991d4a0fa41f982e109323a3c70c8e7d1d8a0b040e1851a80a700149388041048e1a4412083e9246a01a42f9806b041617f42f582a909ea3a947648e191c8237dc26293a51cb50016002814b00a6378415fc7932471052e91a8e850131014e1fa8eb4800b02641fa8eb5246a0fa403485f300d6082c036805307ea17ac77c8e191cfa390438882bf000a3a749778345077a303c72d8655042d0016351817d06b6094c42a92cb1cb607e4002814b1d8a06fc71547119c8239f41f485f30f5e0fbc2fc8a1b0e661c4418b86a5077a0e3c76a85a71d3a15d41ae8b929437390473e8e1907d217cc1058ecd0a060b2450d8c7e9df348d4742c06900d601b41f483f305c217cc1058e191d1e39f472082c10a360ef472d81f92759146e7208e7d07d20fbc28d8e9c9bc33a9424b8ec0817708a434b8cf31cfa272c747826b01751e4e2fe85eb00ae53e427943f58f263a942f98461045217ac3d785fd07ea1a5c9338ed524e237847628e850f223b42742c3471be71e5c74e4de18f263a9434b82290be611842f587af0bfa0fd493393c90ab23b446a1c78f1da91e4e3c98d0da76a37623c9c4a71d8a1e4c4358ed50f1a301e3c78ed08cbb1ebc353865d0e661c3a50dc1f91cb51e4e24783079d3a1eb42f983e90f560fbc720818d143639f41c2826d06b6301c65c83071daa1e4c3bb8ed1196e1a5496b8768860f1eb4355830694374cb450d92129a1753fc72d4cf38f5e1eb4230948899d34f242ad94d098df1eb435687829497012c9e8486b8f5a21aa453c7ad1d0921ae355858d0f050ac602783f307c20ac23c6c7ad0f561e3240ac07124811e361a38d428cbb1ebc1f983e90d4e4cfc170871885634f0c63e82b881770a1c02f80591d1e1a9c76680bb1bee0ac476487210cb902ee02f86a71d9a0a1c02c8e8f07e60f8405782b90cba02ec3938ec08117022c0cf8e5a8d8f1eb43c187850ada0d64453928686631cd4198402b805200ac6f04685898a11c2198c7af0f560aac77c43078b1a1e32182cd0b0eee343216fca570eee292a137c59f0f0d085e10b8b1d174e083c57f42358cca1e0a02fc7af0f5a08a422f86970cfd00ee75a8ea50936376201bc4110f79009e38d851d0e661cbc06886c71f8a3eb4776935d1f7a0b7c7bc83051f4a0a345a480d11f8a3eb47d2828d0d0a00dc7d8843f04de009c1838fb908fa11ec34986171f921ee43d9833119e6516c6744027804e21aa01bc03700863ee424c92ef1f7d00de01b93731f5500de7d686a304c6017c4289237046a497c01d832d006e3ee47c49339037a4962182cf791f5a147438d804124723ee418284991f7e19341c682051f3a3e3c22181f916224bbc04d4305920a3eac0208f79060a3ec49cf92d307f23e72182c2c10d46018421f826906090b7e28e80d10d8e3bb49ae8fbd0e661cbc16f806926723ee47e28fad102a0a346378fa4902b3eac03386a318de3eac0348fad1f4a0254131800b102a00ea482c06d24690c1e183803a90d7497c183c86b060d0b7e036890505be03b40ac93488d8f147406887331f5a147439780d11be61b1ca824df38a3a0344a838fbd0d4e4d6c2468013001218fc9268df71be654347df84a72a163ee2a86c64f0b11542e23d847d0ac2542634991b0aa0f1474068872f2a0b2d245d78fc50d922eec4d48b9d05f62cba363cfc5093612847dc8fbf13b248e43278fc91f4a1ee43d9828d16ad1b163628bef0d922f1a362c6c70d8a2f22490c40f03d920fe31e842b03fe1c2441f8920aa0704247588e6aaa03103418784509d43037475054ff840e0fe2a7ec6410866081aa7dc13f0ec60e5475b40058ae20012406c34710194cae035803f2655165e2cb9424a9f30aa44e554f780b209ac04452878d464a1a8a0d08d212a099c7924f63a1d63d8c1399140a9eb4ab404d840d062553ce31f9444a9e352ac98e545b8816516c22654ef807e4dca8f5c01523d5508630a8409284122fe45f864aa9db10443dd4de78866379a8d8c6170b9246c271ece3d25f607f2a75ca2925f6203aa6ec41102254f1e2ac93c6a9b31f4458254bf81ba50b2740c0dd1d0152c620081e4a7cb10b4100537b8eee15fa94ec25b04b219949f24e7f8c6e39fa930c42526f5449e20792aca21b185c44d43f187e2017436083df057143e631c94dca1bf199494e500d8c3652c2445c427111523fe03388fe912310144484ff580f252fa150d2611cb20a8472d83429e673ccc86f4ff1a1f23fc480682c31fe943e6886912721f1535e00d8130a9a709d41378f3499270f641c4462f8c5e18c43168c929d17156c74554d18ab20d42a64c62f0c622c8aa5cc077256152de03c9216a957004c00480caa943) (ReplayFast.packedGroup 6 0xf8406182b90a1a02443a0806480c300ac4e586c107e60f8406182b90a1a018439d80ff012202245e94091805649c4027845f07de17e4114809081ff4ed40a5409180d2028494a8091247e38246e380fe811313f427d8e1e806b1b04286802b006a0afc2868740806b00d403f86c10a1a030c044872b1d1d030e28682bf005502260158697000a17f42f585f924724f2415f8cc709e65074406851b2675019e2f985eb0cad018638f8ecc806b143401582bf017600ac360850d057e001401a873b00c23a2474984fb0e3e3602030c72b177100e667083f8806b00ac01a805f000a1a945da8bbd0eee3b5201ac6c10a1a00ac02f92711396013c22f80050bfa0f842f983e90bd60fbc2fc8229247213cc3c980c327923a2c2ac835100c200e43548035100a0a845974039805648e42fe86c10a1a4f242ac8e8b23621e4c39d803880c300ac02f92710916163c08e923e80733a3c3d5872b17de2fc43e58be8806b1a942d3816b00e24a52015c03925b2018403380350a1a00ac0028ea51cfa00bc34184c100b211c444f8809011209b474e878d1da21eac3d98bc880c33b240308035010e3a942618df680c300d4286802b000a32fc03084731d910186747803908c2019c01a850d00561eb4114826b1d9239f42b580610d5e1b4201cc0391d69019e01c8eb500ce118401a850d00561ebc1f987ad07d208a47648ea5010e1a442398df719e619fc74784c31cfa1a9c76682e305862d8a033c00500ce3b342f983e9267e201472d42218386025a033cdd9008200d438f86b30d820014752868309820c1c7478221048a315c14380671bed08860378220860f1bdc01a850d00560014176873b1af900d601c80351a1a3ad20a5c3311d7100d601c8eb51d4a0fd401a814b1d3a09b473e86af0aae1f7c16c8e1900aa08a467986951da23a740178005034a4a3a0a5c78d1da2122400285f307d2123c685403587ea3a94760803502961e34768830710d6350a183ced11d4a17ac3d585f91d8a159429f87b319a9052e0178683000a3a742af8e7d00b20c1c7628a190b4a200476892050d2a4f340a587a918ae3e22183c00507d20fbc1838ccb0b1e12546618ff51daa1df465a455f9d3a001411487df0d5e33cc16c86951c323b4402a85a50aaf3b149b5830687eb155c74783f51d9a00141f983e925b239f417182c31949155e747826b25b239f21fac3f51d8112263cd8ec48663010437b800507e60fa4482938f1cee384c17582c916c100d601c8eb5000a1ebc3d6822908c23a9476480870d220cc46fb8cf30cfe3a3c01a8e7d0d321a9c76682c31a1a09ac02c927b29ed0fd696c865c80c31ebc3d593fc807300e40308ec080cf1b2c0a540619d4a018426084c300ce3b22030c55f1d4a00e4015800500c215ac76483f50b963a3a1fac56b1d920fd416e80ee87eb155c73e8683000a38648f2936f18ae228c6fb9205029501963d783f307d21c3c07786a905c10186030806500cf021c6fb406580c200e401587410f563b246fb80470552315c3c586951c323b4427e87b31b39018638d855f1d4a0fd401c802b000a1ebc3d580610d0a1d043438ec91c3239f4341814b05ba019c44a9263250e15b438c86a51daa01942448e411d8a1a8c3c68ed10f6635fa351ce7d07d20fbc74e838704da37640dc934c8d0f0b6c35487188d0b00e401584730d22157c1fa86851cfa1a8c73e8e8f1bb20fd400282691d3a114c28d8ed1180e38ac3438ed480c3018427e88c28d0b1eb43d58dbb152a1f1c548455f8abe3b322e5c72b1af915ae3d787ab2429157e27d80050f56360c3e38d8489df2a843e38aa488e71ebc3d5869105561bca1fac0050f560fd2226ccd30eee33420a5c0350d0900e675280390b5200142f587ab0bf2052c2b28ed11a3a1e7c29f87911a6a3a7476a83450d0e38aa045c0050be60fa4388403989de3b5476280050f5a17cc1f480390cca1e0c2c88d0a807313bc76a87031d8a3a9401c80050f5e17f43d685eb04521134025824501161ab433f822504ba2814409833118ae24241858ec909ea37dc766871d098a2a32045ce9d000a39f4045939b1bb1022e033802f04da1b1c3528ecd0abe386423987ff011511ce38a926311724bdc9438e4106b215b40da8814889b3a7475287510f5e1eb41f085eb07de17e411483510ad638ac12383330a8600440208caf0cfe3764356826d1cf900e638184ef000a1eb41f487ab07de3a947628e9d1da23b5434a93cd1c561da401c853d103a3b243418473112a498c22685cb1cfa09b49438dd90ada205a2e5c7ab0d2a1eb43b480050f5e08a43568c6f0ea619fc2e58199132d11363818ec51da21eac34a881d1d923a9400285fd0bd611347478c571bee13d42628ccf0f8e3332226c2ed1d3a0f841f4844c903b3a7400283e107d20cc47478813089b113440e4a0d8fae1f3c66e48178f0e205c1c24753a79a1a5400287af0f5a1eac11489051bba36f450686ad0ed231bc6e0867f0b96060c4cb47038f1a3b442778ed51d8a1e340028687143638aa351c26b1d1d1a1e7528687197639f403386a3044e11642f587ab0bf204042a18a1d0ad6225438a926318fe4a1c94486a50ada3b343c3835904a61c2438187531b5932ee3d686ad06ee1e1263fc7ad0f061e142b68377250e39f250dc0050f5a146c1a281c127f6)) (q (ReplayFast.packedGroup 6 0xa8400c801107f2025422f88091026127c24b8f5a8047023c044863f007600e4150809108c2008c00c8011299e05cc1fc80971026119478d849f20f9023e044863f007600e41508023003202f4a678173011e265c4f48a770282419205ec6730cf61e0c44f846105be431485f90d3017a1c8c27d9203153902f6011801902f619cc130801f01e2227c2309067217e434c7f38c212135022632b803b8072104415087ab08e219348e683e7089e3964238801900220fe4110846108be3aba01cc09108e2004400f8487055e1434326851d019a228c05e8331011217342438471055e19cc33d8783017a13b43268023003200e48e681d502f608da01cc01f07d20f8401d948b007102f62438471055e1934048801f0022147406688a30a1a0064049808906e21222044c089017a1a1a1b8c46303aa255401d91cc855f13bc32b863f0c56121c992809108e216a4339866b0046006433d82af0b9e1e0c3b4848909da05ec16f8371158627dc55b8aaf14ae1d5c63444ed8ce6006421793f307760f6c04d8387061a09721b8c7a7039a227c23087c7155a2ad453e860f090a14ac8b691790aee13e446b42af8cae18fc992809106e20abc2608463125d130644f8461216a3f7c27f90bc86e34c941b84489914a2742157c023003205cc44f82af09fa13ec7e884651fc90abe011801902e60abc7e68fe108cb1a14231c929041a24d2157c023003205cc44f850320fe430c0fc89348077118422f803a817b118422f80bd10024732048c6790cd6103c8d286bf01220abc24486ea855f118c9fc84710cd619ec002931701360abc189446388e219e4335867b0862505ca4886ed262e0012048c6bf081e46949fc81d308e2118400c801108be007c4d48463282e033c04884ed0c9a473401d8a790abe29f2231c4c113521afc4b9897f0032007c0758a0b11fe231c23189091285118e238889f08c6119470e864d0e524022484c0dd1269231e3e48aa0898326a435f81d30032007c4bf88c701d625cc26088ff8df61be451544c188e2227c76b87c9239a2a8432684c0918f4fe40e984710022007ca0b80cf0122193476491cc8983227c23084c10df21c2451846bf8d7e02ca461c3e108a122e613882631e79227e44f80b291470c3c45148a58f8e273a44fce55113e19e4339841129161c6244fc89f12a1228e00c8001239a0f841f98003056522862208443222d227e3e9897e85d314ac08482e9111102262388f990c9e19346f1808884d309a452d489588164a92435c7e50fa229aa34ad47b0aba35922b5c56b0d2a269a42cc5cd27e61e1a16fc2df0ef21dec55b483780060ad2400c46108be200240ec00307e60f8418482b4902f05047e743f586120fd240ac1992045023e04790c09027118422f94a4901311848ba48059cd6042473848019b72370a3f4c7e903fd1ffe36e94508fd320dc32547bb86f2026a3d4c10703511afe35f91f28f3f183c3ccc75b23911d4e314841d28a2044c3a9479388361b7c3dd478d883650c23afc15114d9169631285a48ea71b7c4344715a4ea514c2a447118b82020c0d7470f84ee037468f470385ee39b2365c6210d8f1b7ca6546bf8022007ca6e80cf0dbe51420fac41d03e90d4620583508d670c741cb877b24a51aa687190db04d63cda351c24d0ef243fc86e82711e810d4619083b706a11a562b589e504322612343c9bb14e202d450a46859306271c0a089a68d070d540e0834e8cbb38cc8a045fd8fa627422e5c7d30fb62b0a2d2c46308be50f22b5c56b132608344db456b8426083c4c1455f8f922a022abc5f50ca90a8630d87ab08c61194150453f80b60fe2261c30923f113068c4917709fa405a244d1a70dd90a860ea82a0890f25e43eb87c7157911ce31f859e88e304744aa445388664f9a05dc63f017629921fac43124d90dc600c8de8866300640088094860f190415fc61d0ca90ac630d92c685431904300426994ba11a4530411d8022006404a845f08c204740a5d4090942129c8ab411d9ed2118422f80ff9ec2030e24c8f5a8177121452f40b392f21f1c4bf40918c32539a047c46108be42c424b90b8811710e410340899bca4732032c37126a50186332866f0ddd017e207948a80b7190432a4037a8ca3d1a01ac40f0d7d00c60ac87e88057159ca2e8568800b186c01b4003805649c4002834700061e8474e400380063b12002c00300561a5c2f585f9000a146c2b493c8800b000c7688e9d0f3e3b12001c02b24e20f841f78ce9000a00ac4e5800305623b02001c02b24e2272ca7c86970a360cb41438e2b1bee022c01892392792376425d853d0005001601a93b50a1a00ac02f9271000a4f2415f805b1d6a0184093809880c30f841f7835124d63a747478ec500c239f435687991da90186134808f10b23b543528ecc80b700ac9e49239006a1a5c2fc84530a364bbc99d40359bb2030c01a802b01763ad201ac0c31bb200ac02d87af08be1eb434b928100c2507401a8ec91d9a021c3af8df680c300ac34b851b1bb21ebc22f87ad00b64a0401a8ec91d9a38ac72d8087032622846fb405b9d1e00ac02f8dd9006a016c3528ec91cfa3b54043826b00c223fa02dc05b0056017c34c800500ca3a0c27d8487114a231c05984bb24710196002826b10b23b32030c0291bed00d601a8dd9005601844e586c107e6) (ReplayFast.packedGroup 6 0x10c4219841f0456005c010809b077a05c4146845f0c7a098c4fe89870ef204fc83782c1058646b2131c22b04521de4198898d027e41ac131906e866308ac177824d131604fc837428d851a1de411590ff20e209344ed813f13190a364e989870ef204fc838414781ce034c2178a11140610bc2188a2505de295419881470f8e0a340028a52866308a48704147885e10c451282ef14aa08ac00787c7051a1f3c52989a9149e1d9c36e8a4721ae29140a390f708d229020a3c26704ca026c2178767148e10cc4f083bd069226446b285c313661014106880481cf034c218842f0866039c4eb89dd13c2276c0a389d281cf039c4bd4147845608a4177824d04624352073c0d3085e251c33e80d3085e19d43c281cf0c7a1aa42188017003a10cc07387a7083e10ec115894512721de41cb831d25ca246c43d87cf0f8a0d94a2083630dee051c34e83308d53034c218893e88ab1c2406e94a2851b1f4452640d39186003c1168017045e0074146841112a20fdc02e80010d821154069428d8cda19f43548939125e102c207876b001e08a400e828d0f6625d2146c0cb051924be116822f134e0fda146c28d05220a3c871428d9f4e0a347d746a980ba476c4db840b126a251404d83bb0d5224bc4a182310cea19f4114875914a626844dd8785157e1de479c49bb845608a413590d8934308ac1148e6c8d5319b433e876b045608a44dd89f90d52268487e82671e9126ee336867d0ed6273c50387c7141124d6207892b126e08ac1148935117239b249ac40b0cda19f43b58021081e003c0978229126a28045038987020e1d648184935881619b433e876b0042103c007812f045608a44e386a9126a041c4dd49cf845608a411886a8938f08a481749bb881628f43e38a3e936f003c00b8094934f003c00b801d03a6032c00049a184e2098c79f49978e6a19620cbc1951e0505e60bc81970342068c784417982f23d440ca8f0a82f305e40c990389327264c4cb81870326408a4cbc9931e1605fc78c4993832e06840c58f02931f067c0c39074930b0f848d249838c324bca4bfcf2f212e099c84849798efa24a24b9c751067525ae007801d2866044c06741a78752069a4aec61b103e147436e946a92ab186c02d495183a61eac20e91da9287283c3ac8a20926b263c3ac89a0925f1d645034929863a3bda489c513287124265f6877917291b163628b4b16aa1b0c5ab48ffa65a0dc2479c2e71fd619e2066c0130012033204bc4330c8238e4a7e8a0b03aa1eac20889a9241e113c9848096918f05241cb877b084a23ca408c5af102123163d2860d1109229626485e10a8d228e21c890c913f10e4434489783f24002449c40f0c3a4fdc8d294fd0ed2282a2d5c5ab0a56192c96f85488edb15a43b6856490d7190444948698c8224340088206906f186c32a48199d6e07f2409c4170f792026a5f81fe8e2b183c08787149003050471d4033894a00ca3b4c0a1008a00423b2d1b307b207ca3afc61b0c8210748d293f729d2243410380a100211c2e35292070d6a04e2376c07524591bae31f93628c6318c49d9864a8da3012464484810d261f0235bc6b7014a12e2008c011236900d600880348d9f00446f346bf802243ea343c0110ec91a160088dea8cff0044765467b8022382233cc0111b9519ce0088cf68cd700446e845fd802220622e5c0110da11696008870a82d700440b5456b802253922afc0110d9d13f6008921a89f300449494139802204e2277c0110cfd00960088024892748ac33784b8890f156c0da939688e351a4279847a88c3010c23d426f8be617e4453826e806700cc44b93d488bf274c4ed82ef13ad102613182711b990a860018e731cd2099c6e7429599520e7465542699a3a50d469e423787b246920f1c52f0b92159208ec10903c503863d58f2107ed037e20480b5122502ee02789cb01be4eaa059c2310529023e047905b1e4a0604812408fa4b63c240bf8f14807700ec60483a7180900ee1d683b31955008e00880e10001007e00692cc8033428c797826b212d004611b80b3003211c42e780230076004422f801f01762abc54084930fc617f455e94330ebe034c511808f152902ee3e9803a811f11a405a8f94804708dc23884930076008c435896b0bfa172c10782a10fa627da01dc02314b6047400c803b12d6173453285cf090e19cc230867b08be29ac0598783011e1ddc3d5861b04d23aac8ad80bb2399121e011848689db233445a4487823a121c249c0191ffe18742e780b326d25162047c02301661d7c3e78a668033008c24380b30046006424984710f56186c150897f239a15ac326808f0f9e25ca047c41d0c36007ca1985a510d100662388019003e02cc15084ed0c9a03a4047895c89db02cc30d87ab113e118400c91cd1ca239748fa895d0a06380a047c89f011d13066b2947528f5122606a85d0890f21ac4b542df81ae0b7a232c111255903c621780f088c70edc922437188620c248f743319ff643fc164912e85bf3aa471a42af88665402130c42f2a01008e0118237807625aa110c4051cd503c61db93bc817b10b440740978e860fda048d2ff0135023e04784c12186140c7f0408f913e130427d84fd1fc9022620788c480771f444bf403987e620da011c0230c3602ca011c0890c7e008c16f86730cf61e0c047803b0072))) (q (q (ReplayFast.packedGroup 6 0x7344a085cd0b9216a422b845d08b6257c49388ad021224cc2a3820d1192234441a8e6b07a2291c4be493b895625042e685c90b52115c22e895912be249c30781090a8e234441a88ad12660834426822112ee054449d48ad928217244af84ab0b9a249c08481db129e115c22c94fd29c6163c2c88165129225f43bc915b2506411a454c9c90a2a2702255c8ad0956143431f88a912b122b6255850d0c7e46ec25589b90a1e2702255ca71119e22b44a085a908ae1164255895294e324b44a085c912be253c30e9379020225042d4845708ba151c2a5860d0ea200144bb4a6b8c32053e31f814e92f7115c22e897a941f18ec5074a6988ae117422d861114e1285641a86d8928318fc15f894112f9253e533894e928318fc5338941106e1f1c53449418f4e18fc5358a1508ae117422c845b12b2254c496895b0a1e20dc0e6863912ee251445788bd116e141426384c90e121b0436480af1282130c49d4a718d865032536c1cd1381284650889cd0c262a3a535c63f14c1299e3e9897c9463117422c8a3094cb186402d4a618c3219524b8c51512e1297e3b391d494bb2acc2dc8a7a94b7012438b4a57891a48b4332800908f9295623e81e294a701e49154a4f8d560d5a35fc419106602fc8d280c50d7d29364a293de9497199c25c4a478c7a2222522c639153128f61ac8a3c948311e49dc86930f7113b626384ed0a8927e64fc847a947f187420c8833001e469238ac75b0e2928f63c3877d21a128c64a288d50af128ae4648544944b186c32b4a2391a623222c0c45d08b21ddc2c04a218f9e2a6a50cd3c10991231631b81cf08ba116c2d888c51431287622e84590efa160250dc1cf08ba116c2f1884103f9286646a896a942b180c32a4a118c2a18444de4a0f88b2116c28289710df225f23d2c60d0f4926de22b80050ea2152c0809413137a53744e4497b8eae18342a249758f9e2ac23d2c45708ba116c3d287572832237a4b5c45d08b205042bc49678ea200122a6c40b2509152e2a585d90a99255e63187e518c625463ec87d11af125367438782928f28a47168928928b116c22e8884927f17642eb87770aed1b4e3698250873b0e741d1839718311f0630d87c09273190433d8206926f13849dc492b883a4f8a44fc5730ade41ca449c025025e04d405f932290d310640f947b387c647723b4d07320ee15bc83a470b8e161da45fb810f184d1da6083810b18cd1c2e62d8c1b021234d2007c00f0ed11b3e007870a8d7f003c44f46a9801e21a234fc00f112500460078010806b003c01a4687801e1b3a342c00f0d7d19fe00786868cfb003c342467b801e19fa33cc00f0cf517f600786788b97003c2e545a5801e16920b5c00f02d515ae007856a8abf003c2af44fd801e13f2277c00f0bf904e6007813884a3003c2774025801e0092031c06304a10bee98187bc8457013c47e4229973e2bdc1078b1480431794103400f801e1eca00bc7090e1d003e4db800f126e08ac1148e6d002e003c354800f004224dc4a682fb127119b634f826b04e23fa21d8c64123750e9630e8c5885e343c488882671ee10b3e118833c845f105c3b7422d84ee0b3a10ec77921a1053e28e865681c3147432c401da4f21802007c00f002f25ec3e38974801f038449b800f045200743d9822d129a005c20d8417083a24e4065894512560e94118908d1f46087405a89670cda255a00bc0170f5608bc8ed401781c224dc115800f002e08a404a814e845f08bc1168a0e845f107c116894d0f6624dc176943312d6044c188893927ee0ec44ab843912560bc4448422d8f66038449b822b001e08a400e830d12a21044a6e867d127e24e4065844f12ae24ac21780b5128e09341d08fa881c324dc116822f1422104422380e0942325343e9897a941f259c3f2894c941306440c68f2c940f18943e0437f8e7e1ad43a0437b86fe0dec1fb4a05a39e4aa2501c34709cd2806026847c8a371a5c28d49fd8cca11f24fcc009245927de05284d7249927a618591d893cb1074a1149e187761e1a4eec47d08fe137e26f84d30a9e18024edc55b1911275e006800902ed14e62e681bf0a721e0a4e9d03903023d424e8c63526f5098e2128262823b183c08e40df8c26037a3cfc10f0f3d030e25080c292df0bcc7504951861e25ba375c5c90dd51d7e4a8875e88c710bc23141e38c2e078a4e7c1b314951ade31e93e487e70f941f944dd89ba1ada01cc3e1007109fe36a827e938f000c73349bf800637224ddc0031cd126ce71c8d7286db10d41b649a78b6e43e24d0c411201926466408e28911718d444546bf882a1afa4c6c2ab283d262e21292ea930f0e8c6e9496f8836395a151c0030545250e0018ca2926b10ac6ab4931942e4f2a1a1c003068519ae1c8910087e70fcc335492f885e483a461c41d23aa1ba40648d09279a2232408c27b18d51aa620d86a885bf1eac91142c385be38d47f282c31fad1ece4b787cf12f51dae36094508d531b7ca01467da9ba104431486c71a0119b630d866d0cfa1b7428e895d09e226fc3dc46758a764ffa2abc1071f09117e2a79278888b1cbc39a82e486cb037437e851320110d8ea638650866317b42ab42f1841e24c2146c2f10889098e0a4881083eb04ec2bc41478c4a471a073c5c32a05034e31481f4804325ec33e80d3085e19d43c2814701ce) (ReplayFast.packedGroup 6 0x4de408083d101c200c422b845d039e132c46485470b5a254a0fac3d101c218d42f1894f0062142c2bc81f514de26f42d6861d0d3e20d44f588c5133107d61e880e10c6a253c018845708ba1e940e7845b116222d446988cd03ea187434f937913ce04042d6854683eb253c018845d08b226e44d285ad03ea53f222dc5e3129e115c22d84c709921b0c36480af27f227244d582af13491e961e880e10c6a1e9c2f1894f08ae116c2658a691162131c26486c10d9202bc9fc89c91356103418793a92a0115e64a7845708b62a3c4e693f90d3e02bc4f984c9039e132c458450b81c218d43d385e3129e00c429e845708ba116c30d89a90d824ee428585a90b5a14fc5378e4b2819142e4a780050ea226a436086350062115c22e845908b6151446488cf11a6132c45b8579039e131c09d94fd13d50f4607087a5006218343058635129e116422d83d10e36203c44489bd151e1a7c02f89b713d6289c46480dd0e1222ec2854889929e00c430683d129ba25da433c27710cd203e54f94dd15090f4651080e10c6a178c4a7845908b60f4446488bb0a0e141406b86f91416283c4f843d181c21e94018860d0c1618d42f1894f08b2116c1e888d90fee141437c89b715711e96018860d0c1616a42d6865914f626e469c8a6e87a3038422c893e81c31e9c2f1894f00620f4422b87a5138a038430e869f26f2103c4f78101101e182c3068a89156634e408980051532196450787510b5222f4465854a901f0f444a7869f13de073c30e937902024fe405785e30062115c22e845b128a237c45788bd119a22dc2a384c90b522a2432c851d141e2a623d2c7a70bc6253c01883d108b2116c0e6860f0f4a251445e8a990a0e141406b86f70df21c245588a2f0862522c186921c8f4b0f4452245e38062178c30689770bc600c4307860b129e1e944dc88a929ba26f23d2c94f000a1d44208850d0bc6180c32c85a912fa00c430583d108ae11649bc81010a96232446987a5127e2a223d2c11312a625c44ad45e38a1a0f4432c85a90bc629d453f87a50cae190444489e68f4b186c3e38a7a8bc7143432c85a9129e00c42f186570c5619044078aa313ea145428781cf15762a4ca6e87a51581203e28685e30cae190431586590b5200c429e83d1101e174c41a889b039a250244dc9a51113073c4a04835929e00c422b845d08b24de4207810127e6151c46488d3099615dc0e7877d13c5203e3d3894f00620f4422e845b153227bc28a850f039e2ac454488df29ba23344bd8ab28bc70f4430d880f115a186428686590b52203c30e85e31281203e30c895b0a1e2a4a2f1c1cd137a143c53644cb88ba116c3d38635111100c6018897c83c3117422c8a4c806300c41e889608063253c2f193f9015e078401880e108ae117422c880f14e61ddc2db857711aa1f1c3e788b315562aa44d487ff0d822a1c54b850f0995203e3e3874f07a2203c4f989a314ba1ddc3e7842d12d62ae48ff805f123a2a7c51987090f89203e9fc86950cb234e432c89a9261a0f4422b84590eee1484a198735239e483c916842f0f0e456a2f1c1e10062253c07083d108ba11644e189b9138a26942db87770aee237446987c7110624044e6800501aa1d444d888c7136a533c4c083ad0f450786018894f07a21a7c4e187c7221a025c4e640e187a218d431e89c50d3e27ba018c94f006203843bb8635124e076c0e6845d08b2203c2db89410aee47fc48e81e1142227ac21687c50f9e2a2c9018a270e122a120f0c0310f8e178c0f0480f8f8e249c5378a7b0bc700c407087770c6a0f4422e845929ba178ca67878721a20fe42db857711ba220c3e78aa913e2294406a88c71475178e2f185b70b7626522f1c7770c6a117422c857711ba21043e789f1133e160621681de83c303843bb863508ba116453d8aab13e616dc216857711ba1f3c4208ab90a3a19642e789a303bf0834407403181c21ddc49381cd07a253f409d85810c2a178c018809712ed00c630a843329fa115c01890d103c2077c2e781b515562a1c7c6904109d626a22f1c6031416035c320845d08b64a6441b850d14f6269c54f40e1924e0f445448aa70c3203844f7889b07a2249c5448aa707a2299c53180e111a227ba070c3d10bc61f3c0708ab08bc70f445338a630b9e26742f18615156653744ba45e3841a10b431e81cd0f4e117422d85e3143620d409f8a29149228e44a4c42f237d249e0e6861312be25244ac840d1382284c1e881cd0c26257c4a48959081a270455386170c82249c32a4a1387a229d430981cd0f4e117422c845b13de18f44428a99117a143c283850501ae037437b84d1145d27064af83d1128216042db85bb02762654a7e83f9147a4fcc521495987a2287c4ac8a1292bf0f445338a5914c625662db89409293184c0e683d11292256432094fd106e04ec45685818f4e117422d863511ae16024acc0b50c2607343d3845d08b6256431a89410bc616dc41a83f90db1256630981cd0f4e0f4422b845d08b629d44f7863d115e22dc54c850f0991252630981cd0f4e0f4422e845b0b52249c4a08aa713de173c31e899d0bc6083450a49418f4e117422c845b0c6a1ddc9a349278b52184c0e694fd0276249c49dc7a70c6a28c2493c3d1154e173c468c097115b1f1c55940df8eae037a255c42f21250f46255893b0c26)) (q (ReplayFast.packedGroup 6 0x4a32302d1e104f610c418483f1081a268a2d5c6050b55198e0a2897888db0834a75446b88da11ac33149c18fa230924decbd316ca1bec5eb49b98e122d8a124c2490096011c06949a580ba26941f849b796e22c8c06e8bd6936b1714572480d964e1c2459942b983622664187840d2a02026c1f289b5125a1b7c40682b8936b26640d8950107ca0c3c2068db1125926c64d88b7093331f444cc49b197ae07fc59149998fc22fc244cc7e1178d0ad691c88990569203636f8793101a46a22d1c9990b451f663ec87d1188526ae8f186a525b9269e21786be934b1b044ea49a386860aca4cfc5e525c1267633491ec933314d43c24567808600fc2b3499580d601bca2240c382963bf40618efa931342a48488265212d1a1e0c68f048c8735c4219864303aa081c34380a90b152606184827b081a5134261497da5823c14792819d1e5923fe99f88fe92f7448c8c0890f8e42460a38cc1d724650dfe39f837f0e311a4673181ec84fb0ae434882b2815b09f40564403921e100a4bbc7e50fa21f846bb49758a5e167403c92d48cff0d1c44646258c4a19fa4b8d3c9056d25ae0eb8ebc810b021457d8adb020e2df24b4cb5f03fe2e824b0d2392201257e9d08ad292b70ecc9c94959883246924a9c7ef27ba07b235dc6bb128b02a425c43a7874e0e761ce8944874f0e741d3494f82de059c01243a787660e9c60b4945983e0eb4695477f9ad634bc3ab8d2c8b7b16f45ef465f8bce197a373c321071d1b5637386d504a10a9ea2582a6844b1e043bf822492834b6499f91ee9187006c29b93fe847b08f4461415582be055245ec0bf11791b96372876e927f09ec18582b289f30f9471c84f89277190c21c91b3040e05942fe49398fa22c8a40ec3a127450d8612683608b97172c40e415582aa0092499c7e1163d24b63e887d917e521a63e887d919311f765e5851117ad1f562888ba08f971f2c5f987dd17e11f2e3e587d517dd02b605f80ad0bd221a2494d4d90436249e3e88ae492271f445fd490195ca1f5457048f380ca1afc2d282e291bf0054004813491b300fc4c447eb987a1fac62048d1a8f64fa4a2848cf836a4b4a464cd390cb11d7e21c875e918b1f446b748bd818a009245dc6fd122522c618e83971a4d22be65b877919b122b602181ca9153033494a489b87b237e2264c4690991222629083b086fb10641be47f388b247f2331c7f30cc50a9e93884f485370a6c15383f6906b34943bc83049037047c062892090230264880480f82ee264407a890a8d7f1eb492440318c3a1afa003c031000d198e01886628fe700c43f947ed80621fb23dac4190f491c3e6a98d8e8da34f743f7890a8b6310543d243258c2a28a211ec30b102108ee211892881cb0c2c13d84190872075411e83250476169417388f301ca038c70385eb0d09142e18e93a289031bd4864445d97ce1174387850b012e12022a3d4c304b201dc9bb445d8f6a151c22e830f17c61f3c5f3445d96a21c3c208845d1636151c17693f317262f9c3e7877917c6480c5b48bcf04ee037449a445d97ce11742d840b3a96a51fc059445d9636117456e8213174a08545f0820d15fa4fe4a098be70da22f942a38a2d000a26a4022805f29ba1cc439a8b691bf62f3ca2b8b370cb21c2406e83b511ce3ff2231c0f12972118a2a3c5470f6b2e943e98be68f4b18749fb91a5008a1a8e21b8939014224322a3c54717ce1e949fc94130da22f944d48005241e026c501842f086239bc5c98b690f6a1d3c0de89e129c22cdc12d86a28f6b151c3688be50f4a026c7378b7f241e10bc5c9831d08622da45f3869f163610b40e787a715ba04fc3bc89290f9e21ec5f192e50c462d423d2cbe70f4e151c22e8afd039a1c3c30d8097241e026c58d841f085e10c41c8820d17262da456e83bd16fe2cdc3bc831d0f9e4e8c5f1887b0d8e4b945a8470f97ca1b463e38be68d87359400791f28c4718a436345798c7615e222ec54717ce1f1c5f2845d286616c63e78be288bb2f9c5a8845d09031f4c5d2445d97ce1f1c5f2854713521b043e78be329ba2f0c22e8afd080a02d436c883110ba16c424045e3820e52d22d8d449166d11765f387cf17c61f1c5f28547012e2c6c208805f08ba2f3c5b4842f0e121144176870e8af31bf406e81ff244a244a2a3cbe70a171f445f044cb896207fc06e8709285911963da876288bb2e4c22e8be6812f19042198411012e119441b44c78c3214749924481a4062da222ec7870439116e349847888a7041c1d691ca87a31074229881b07a2034a22cc0c1018e009222bc049253d05ae321852f0c46074c10291b30eca05ac1f4934488a7013495b946913c90f4664489e48407190c229843323e63594007820683eb10e42fe820283c313f499041df883a18a436880d3009a158c240868f13c900c60ef803112d1077e3e8897c804310cc010937881c309341b3403192fa253c018845708ba1e9c070863503ea073430784cb1192077c1e885ad127607842a3854502761df4080810f0ea253f44f1835113bd0f4631a87a7128a23544a7803113ce53f409d893b143a16c452181591329077e07086350f4e00c40fa860f039a251441c84cb1056253c0fb842d03be0f441fc899518aa49d45219495146d0f460fa80e10062183c0e685ad128107d6496894f0d3e24cc4a781f50c32) (q (ReplayFast.packedGroup 6 0x266e4cd949b09e926063cf94670fb925f606e86fd24c2525c95d46258dc61892468d31f071d092620e8629291a092245dce7f24a24982445d4e126692206a05810f24b90dae384888a851b0a340ff42cd8c7a10ac0a4877d260a0dac48f83d5059903863bd83a1029239fc44080e0916b46dc46347dd88024a42294d31328a61e7a092c0dd1175045e08b81250049132631491bd29022342061c52b0b5e1c52030c06115be1ff4264852901862b944e28643941618fc3d592030c36190a294c0c313e61f52264cad709922b940618a390c7e271456c9203286626a451280ed27da2b3406887dd0e5e1c247bd44c9818628e4460863f0c3a4fe402f82bf0cae02bc2d483f90da2143426485288a970114a1989a9000a515c39a88e7013513265638adb15b24fb4566863b09624abc264452981da504c08093f9015e18740e98981187630fc4db897d039e18ec25884c90c1638347078a19116a14a446686010a9613743ab89a9188527ce31f84578a422892061cad715ca1f1c061809715c5030e0618a3913e6185c5719203082250cc57280ed01a21f7422e8ad927da2b343bb87091efa1b3c7bd40c395ca1f1c34f8a3900be27cc57193ed00be1a7c076840f27f250cc0028695239e115c47583f9245a030a4f9cad713e61f1c57249f394722b945719203012e27cc56d845d158e2b6456681cf085a28de2588709146d28e657287cf15c10dfe9d7837e946f182c443c7a70eee14ac44387c493e718d431c8c3493e31c2406e8866934b18cc9ba44c98c1612c428784c892df0c7498882c5029901860308adf13e225ba2e5c30f134a09ec218840d04fa269c454832f06da1c342e549f1a866279e4e28ae493ab26ac868496f8ffa2b7c030896f15ca480c4e249c98f8e30e24b7cad715ca27244b746438c8620da4e6d4e3012d25be56589c513521b045668277158a2b24202896e93931a7c56393f928ae2b944e48acd15b22b443bc883e93934fe4a098045081e10bca488451076e04d44cb89c58f8e2b8a4cbd4510d2a265a4c0c69f180525be17789c48ad3185c2b449338d825012479c3dd050234023fec7fd15a5192e3e9864a91df1d842b547fd8fa62b92377c7fd09191ae69dc87408d6b15ac903464b8fb6310a12fc4d1065e4a844c0406195be1f543f48ae100c2505c30d87ab04be190450580970c86195212fc64b04bd0186570806104bf1f3c61840618f56186c20889a900c2001434686ef0d6a1ae412f80d10fba3e7212fd3f90d3e097c3258c1317fe30bc4b78c108c97192c3e78c028c971f3c325425f83a610c4228844f239e339c12f82ea8fd31fa457042bba7b60aea462d15d22fa129c7b2488f8792279c1e347fd8dda1dc635392d905c900ee01d83ab0ee11fa63f187cf18491f7656280b515951f5657087d715c5192e4e48c148c6322f441944898912418a316c62d145117662ec87fc87fb515c8e7817285d3188c174421b91da1f9410d428d911e0ff4210828c8c5f0854499421b84362662316c1071d610d8618e83608b8b35342428d4a8a2314443f445ab828a1df4712454d91023892142c7091b45086e15c892d04360a140d882e9883a18a40e987ab0866449c908892b1a0247cc1e2937701464c3a142c285042a24e2142c5df0c5e0ae410d87d1050a275415c89f10bbe23142e2892d04360ba469880d50faa35b4a3d87511d3616aa174d47b0ea2181c3ea83ad07fe0504174823113e50a162ef892d0c5a191406a85d108ba16d4a2886cd03a61eac49c8bdf0282098c5cd91ab076e1534186828527222cfc00980d3076a4ac483a462d8bbe24b422e85b50c5e51ec3a88607127227ac5c3814107fe0eb459f82310fba0ba6325863111de0f4c93b421b85d2086ca6c42e98bbe0ae43e8845d0b6a177c49686450d16034447980d50ba237c46f78b050b6a18b430389cd105620bc41688cd11de192c1748bde91e72c142da862d0c0e23cc41688ef0fba192a519c2311f2128c6234903c8477051411d4a2f876e4e52513c14502822c3a510c66f19dd0d862118360943f0eb45ba4a1d8502279a19bc3d5066d286e5a386d915e5285638c813486c30e7c1b049cd8db2273408e80d51a0915ee0a2877b0af5284ea7492ab1ac928463bd8c86941f147c39f4a0984622cfa501c3a307fe0c740858db2859f0eb41ff82ce93eb1a3c34994ec93e71f9465e49f18fa21f9467a45df836226642ef89ef861a10c4907892c93d71f445ac49e7886a4a124f1cae7016a2c224eac7d10fca322a4bcc03b07521dc2479ca290db233aa1f8c3b712f109f613d893f07e209f400188f292531d6448845df8bbe06c449689d5040624a24eac5df0fa24f3a4dac7d116e1177e2ef860711db1f445e545df8fa22f2c3e887dd03621f4449689d50bbe2c140d88203299226d432588ed13bf46bc4d845df816a1b64418882f105a22dc46688ef15ca26d432585df0bba133436094cb29da18843a88bdf02122a0a4eac2b916b127360f386d91a0d206609f83a3103127262bc8c3a938b1b6405a8e00917f144445f497d985a11a461f47a9875a1ea2487caf90db22d32395cea715d91a2e58280b516b116ae31685aa8cdb19b434544538e56243a0bcc17912f90bce2008452845b0bcc116454d885e15324e1c1891411198e2138662934701a447549798612) (ReplayFast.packedGroup 6 0x28b404d842304b6239c37444e78446076c207811316d62c749f98b9508aa2f42111c1db0446139c3ff8baa89cf469c66f831501da2c440778b5f174225447fc422383b62eaca40822316210f5e13b8934844710b40e7863517462d7c5cf8a371741076e0ed8bad17e6189c9bc811525fa469c20794dd0b660014a6788c914de239c20f809b05da2f5c5ac8b2316e22fc44be8b9a83b72fcc0898bad081e4fcc3a781db28f6139c38d87e7124a2114196928b022605f411183d689cf5144a3d874f065a03b44db80ef27d251448f9840f1aca4fcca3d84e70e9e28b4a70809b04b606f40e0866d194e335c374c5af1fe119165048b588c13044c5d345b382262fb2261c85b119a1e62211cb91029a2cd220dc41b077a51b21ebca6d21a108f6064823d0dd2130a15cc0f90269097e13d830904bd086e06e8b7a842b0f1404d4211a5f629a20d8caf901ba2bb2089c1b1022626620f8cbdb11762e5a089c11303e22262089c21b2382085449684bd022607dca6e94d9042216ca10dca7103e326640d881f1125a249ca6e821a83e30ae420793f303e2017c0e9832d125a26d4314947b28a21d4c8f986230ea21a34a70876f2936004c05189eb25ea0bec1ff841f08661f4449c8b9b167e073c1eb42b983620ae4496832d13d6106ea80830f07ca106a15cca830436249c15c892d08224fcc541828701a20ffc90189b511da536413b80b5039a084449c894b08ba1e1c3e88b9b14da2cfc18e84231bfe1fc215cc1b113de0ae22dece17027e06b215cc645125a0ae4541889d04361044493894b255a4fcc22e89e121a21f4453642b98c8a0ae444e4511977e11545c642b9925a1044541821b29920cb44da892712720ae4a3d874f29c24fcc95390d10fa21e542888bca85732a0c15c94c9143a1f445e58b050b7a2d643048bd6943b24b454182b90c42532c36087d1143916cea6487d10b662f2c5918b710a2314445eb4a1d96b228745824a83925a1914a6e889c863f0c7c5b74a8180d605ca53fcb4f04622cd2285c3930a1529f695e93fb03dd26063a882ce821f041c0878c0a87af0c7413b8231049a0e4c73283d691030ffc1188880917f0ffc4c046098c1222fa53dc3db192517661d685d894f33eec0ee904291030c741c988808cf31ddc3bd8d508c0f19e410245118c0e1442433c4b110cd14162f08504829b0c740a641178772045a2bdc5bb0af529364c98a4c85774f7415d48098c76202253bc60f1c4d29d631a9010894716a42514215865a0852089c32d0225086e0be821a8837106c6d8469188321a42461c1d711850bee3d682fa943b2f2c5678bd694370f74a0a4a11881e35948f99203020202bca2893f3166a2d9c36094d5172127d637c8bcc93bf2c345838b0b29aa2c3a4e0d4dd13ea11e24c0c27705de202a459c3ff0462260219bc3370525229645988cb114926061c98da490170c741c9880a92ef02d45a2468b8d162f2a494c4b1125105361c9814c92a326f438486f916d9244e18e8397130124063bb8a1090d3105c1de923c906b1cd4a284117864205743f28116902b01c47f747e583b228723f0ca1b173d0fae1f5922885ff0bfc17e8b2c8fb310d412a86e68f97095c3734775880a540a312c6650cce1892390d26f26311a1e21893428c930c0417e8b4682971ddc65c40ffa8c6052c07f4647893e45ba317cf6f1e3215d47af45df84ea42a22d1c07725e912260c18686875f44948c7872123190d2e2d1859e842b044c41a8489042a1f6410a83af0ada191432486470bbe240406a82110ba2244ca6e91f31aca39bca3d94510c46026c1a5873525863d8c564421f82924f4a10ac215043e086c3ba862e8913122449345df8fa2300a2dad3af266a03c2296c8151e3112ae470807c891314b420584ab125a20d4089856d02ea14b42ef81410b6a191424445df929221a410d80d50ada19142e881750b6a537483181450fc2320a14dc00305363c7a296c7e5138225dc3f2852d0435044e22e81130f96226449682110976177c25e94d8913320d449c47cb822620d449684bb0bbe12f43e882b9160a2d6436c89df1055044e0d8811312a223b2089c89902261f2a4a8d4dd12591dd6a6e88688eab133442f94488a5b48044a8431f81ba2f520e8c7550a5a1dd418f81d094e719c49394835906a29c63e88b8685d353741744a6f8626114241ac8351d2206c2536c77b173520d641a821b124d20d64968113882e044c4cc43058f0e4344182877b106922fe45f86d894d3083419244f7863a108c97284f6885310a4a274a679dda09ac7d54a63a56a1a3439c4a5da9361ce24cdd2bd133529660418f3094a3128c7b4417b801a00240bd42438cca090a136d14d222209b47b844a3918a128c2548f5a949b40a480e818f1e09292603c8172948f03d49414a458b56500498247eb82fa1faa46bc009025d0aee9dc82ba896714ac46b8e7e800f12cc00345ab8c6a16aa521c42d0eee2002448c3b311210dae1ff827706d528f62ac899e90f709dc3bb8934903b1dc491547f18fe221ec40e454d8c6a198c3be81450a99132e31e84ca8bb3041c0d485d90c5928ee21681490efa4a8c9824a199a5235741268cda8bb3176441149c58eb6043c93a91f7296911963b1846529f620e43c889c493e704fc1d180e68fd716ec3f549c590e20bca141c28323e1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22721bec0a5019d0d9608983f912fe33121a0c4e327b90c1652884a3118a12948af40898182505c08a845d023e0222056c0ad19aa1d6465740ad8eae1d6c65840898182469c056830506820c3c04489ab141d0d0608987be815b044c060874f060a350437a881b022a11744a58341061e022407680ad02aa044c0768909163a0c5480d81f921110d0640d91a7022a11744a5874f06810c160608623234e045422e8527129603b40778304868311ec29390cf230a45941fc8497094a45cc9cc8f74862b044c5b58bed163a20fc5e8430582262dac5e28be9163a0d945e840c1822a1174060811f8b9a18fc15f40c192ae044c314878d0182182208ac11500fa3fdc08f81151ffe255a08fc4bd022b01f418a8305023e017c08a83410f8e1f5c6a343419a8a1f3c6a44305860a0d021adc35b17090d0608a8b74860b045418241c18df228ea08ac31500fa15b408a869f00be103c2189413023e4fcc227878703820df43bb877b06810df686883f90b6e464a1a0cb970fae357a08ac11506730ce43e3842286732eb43ed8bf2822b0c541be811500fa1ec43af8d6528f650cc080875106721f4c5888b8906820ffc5a34339975a0fec19c834117350df62b681150f0e0df41e084e684471f6c111437d972e1f3c1be44e7872e1dec8a9437d972e1f8c6a84115822a1f1c3ed8bac822b01f418a811506fa108e3e98baa86fb108c6bc436b86d61f3c3e98d7486d735e43f18db6822b10d430e81d3083a52046b294e928f6514408a868d0ede0ca435f827b050223cc01288c925ce05721a0c31d072e4d9c463411fa826045408f84310e9e017c4d480052922505c9f488e711910ce65f9875f16450c560898b8100fa227402f811306820c5444e840f0e9e02441c88b9517b22ce45a9831d04620ffc3bd875b0b5e0ce43fd87a2868301f4a0b889c862b533444e422d8c52074ca3d945129c213741a0407d845a3ffc03e8b5b045a3ffc03e831506b71f1c5c34315862a08b434f8fff00fa2e145868b87299e2dcc22a8b7a862b08b47ff807d16ea0c163e98b86845b01f42648113024612f45f5412382262e0203ec22d06d6139c03e869f0b8a048c69187d31a2108b61ad822d0eba14f41b584e70c3a01f434f81590c821ec4196856d0dea0c142e28315060e0ec40da81c125a6081c1ec8ce70a3a337c288844122390d6e29e84e70c3a01f434f81590c8208b43d8832d08320d6c277436b8dbe15b403e822d09ce056434f837d0f620cb43c386790dd2171409186f50efe35b46a78cf11ad23b641b546e980fa139c0ac869f0ada08b433c878706fa187432087b1065a14f43ae86f50b8a0c5489886e919bd1e6696982070df70f6467343158c3a1a7c32083150dd30c1c0da92d3040e0f641d8851d19cd171630e86411216226c8d2437d80fa08b4273861d0d3e056432087b1065a1064277921f06b70df48d2801302ae181c03980750fb615b43c386f50efe19e488a908922f615c48cb81c10b8a0d6c8aa46df8fb608b2273c113045a1ec403e832d0ada255c893874f13c20eec37a8d4109ce151c88a87c71431144668a87cf1a250d0692a856a845b044c03e822d16d61a7c5b887d316bd08b603e822d0c8218742888341084610746b287ff286620dc67388ce86831444116807d0dbe0ec469c83408dbf08b4444807c8a2301f4116869f0c822eac6b291f3175a1f3c18383b128a22ea40da8d390dbe2814102422d822601f45f58bed045a1f4c5d3422d82262fb4215863529022f646b2810117a21c243bb875b0f8a246c48e891f119647fc43191c914ea182c09d8bc526ee469ca6e80d716a608b45f444eb8fa62c8a03ec07d0fb613ac3a786e9163201f4275874f0dd215b420793f30f0e0cb43d886f501da1d74288890120351ba6275840f27e61d3c03e856d0f0e0cb43d886f50a2e1ba45ef8b67179a11545c846e981da1d74288901a8a2f1ddc53645118f8e26da275c07d0f8e2eb2273c1131ab5132608987c717d9130e3e38b70859b1f1c3eb8bf084471f5c5d4407d84460b3403e42238446108c03e42238992088c03e87ff286652048f98d6528a202bc08086c10fa62f2c5ac8bdf2886182c26144c98226145c03e44238fa62fca1a0c7e317dd0b363e98b70844701f40edc7d30fc62fc2060c7e317d101f60ed822300fa03045b781db044601f4060840f27e60b346428c910e12053463b42cd881e4fcc5cc845517a90a960898bea81831d3c20794dd27e6030458586350f4e073c5b18b6516ce2d74258860b0965092e0898b6a8183359420793f323e6514431186c1020202bc19680c113be2c220a4c1490efa3f52060c1cf081e4fcc2b687871aca51ec1a087ab03a647cca2882a507ee107c31194dd0e9e18d43d38511018228443bb8a3721a22e3c45f8b3281832d3422a8b4480fb088c0ed832d0846139c03e8b6f065a076c111842309ce01f420793f31642132418f94a3173101f697e862726f204548fe80c1004a1d3c2b689a9000a533c69c88c909d603b40da81c1037e5384246809b00fa0bb412586e9059a0c141fc94a516ca14545b646e98f9e2c7a166c951059a1f3c5cb44c98df61c246d3442383b6088c2738423081e2fbc5b786fb27e62e640a68b3c8847504c00294cf01de03b44a884230f9e2db2211c115023e1d3c19684c929c2) (ReplayFast.packedGroup 6 0x2bc0598b5484c720fc002861b29961a343a88bf108221eac1968bdb0a9a042c5cb842f08a21dbc59d8a750e923c8446a83f710e20a7c1678b5483e320fc31f81f1041a098a0f8c83f0c7e07c4131cb01144a34e429041f1800e20fc201810724ea20bc4138b3b0cf22ee2003c83f17062fc431e842d000e036c5d481f1172e11345f780050ece0e645ed8b0104c611742408ae102121822240c63f0b9a20da1ccc83f000e07c45cb80db175200145c1876717b6098c22e863f0c362fc4216863d237a504c15f8ae102021c420f8c0db175204364a48b82820b10bc190840b0f56186ca6591ab1e42495c18940db8fa62fc2003cb8303ee20fc003843b04260e62003cbf1107e2ea4003800501b1001e5d4883f000e18fc5f887c717de186c41b8a250b9a2b841068b011a72226206cc7c717dd001e5f8845d0eee1d44216863d170607dc4a48b9726e21e1c2268bef0ece2f6c0f88a7511aa47fc46d88cb123a07443e2800715c205d410683a3160239bc83b40078b5e14ac5c18949172e2fc431e87a7039e20fc4b68fff298a2c04218860f16da4724259854508aa036406d87070e020434082846b000d11363e38bf0880723045ed4399a4d23ffc57043658c36204a1b0c7e328a90cde7b9819320a10c0e9a1821481bf042406f42e999fe160467d41fd8c7a10b40d681fc849309241254297880a523c14b42938c2a100a124c30d033b049441f4199906220bc42e8873066d065e0478199032e3c3a0ccc19924b6407205bc0b70a5a06940ce8f02816f3c5483a819b203d008e01180b6848714743a0423b9b7e388c6e181811c5d008e01185ff03a617b416c8309061a08ec790802d0d821b148fa94ab09ea272c47b846e847739640e981d5181a1f3c59f402383aa08ec1de8023016e0b6472c87b123ea0fe403a8069049102de21883df08a1008e72c839903aa0fe4011823b07760ef42fa85ed016e47d432a800907be17342e792ed08fe51a43e08ce5015a117476d8ebb090a113205bc0b703863aba011c1d703b2090c03982d9004a008c33083031bad090e11d83bb077a0cc42e681c308de092447f80750486485a124c46f24e23aba11dc3df2709080e1f780030699019620794dd00ca05a43a7899728560f12032cd6529ba103c31487bd0ac6080c90386cd04921eac01081d329d247cca2b939125860f14473842f00ca483c39a836484070eec07d4169881e18a43de941327ee0114a2b92b911ce045432a863f08b903ee26482a5024635948f98101015e03ec1259203107e1ec40b487e701120f148f04169908a0bf43b5949c81f703ec3d841258f9e16ca07dc4c9054a47cc0578d65020218a44228123063a00843f8839300661f9c04480c90d8e1eb440d883f0b6604fc1b0863d10fe1fdc09287ae80670ffc13b82ef046236ac14940218d3e0084101803280431a7c22e81150f5a03ec010845d0d3e05a4422824b0f5e1df43849305148a24743fd887d142e08ec09141698d3e16ca07dc433081e386c07d844e82271e1c7ab40fb861a008422e81150d3e0e443d688450f5e16cc41f86f9148a368c3fd831d142e048a010c69f08ba045401082e9006716cc3e382a4804310cc2078113234e29bc01993770866081c2f291fb0142008402285fd01f60b4c70d411380664ddc21982070bca47ec0508021008a117408a840f00c2339c47481130bfa09ec07d41138d3e148c0778113107e206c3d78513218600d67b3818720fd00ce22e81150866103c0e9816900663a342f285f323f64de4022867b01460fdc3a1844e8067117408a816302d21fcc030869f0d8600d40198921117a4b442e887eb02f20edc24088630dea3db40c9904c806705a401a86c308ba04540b187f300c21a7c207800f03e617ac3e88033119e232433e4033876e0dd44e785d10fd6490c43186f5221e4ca48778f6d22c23f048bf805904ce00ca467c7eb0ba24aac24088630dea00fc46747d182d2058c3f9869f0a4623b40078169006a1b0c22e811502c61fcc03084330d3e103c2e887eb08a2252489387352662236443186f506ea4e9c8778fc1232a0a443e848ed886654040b481630fe61a7c29148cf9eda067c8a444818ba21fac431848081f710cc20781d3119e3a3410380fb00220fdc2f59378919f10cc20785e50be61c649bc48c9814e3192393c68f0e81114e229897b0e4e4662462d0d904d63cd245fd0c70ae242e23e5c4350f021f2a44dc4d50b150e1e19091ab085e0edc3c0838704ae0c4a276c60b09d9226631f942e8227044c690406182260182444c1131211218e0898d408173044c05c485b82262592422c113172920fe0898be89037044c5e247fb82262f623f8c11316391f9e0898b528fa3044c65047bf82262bfa3d8c11316711ebe0898bd08f5b044c56f477f8226364a3afc113176d1c462d488188df72bd437d8af686d71f1c5d5422384460daa37dc50f15f11ba6066931c8dbf418424790b48a0b18cc3e2891d123e47fc3fb85050aed19e61da871085cf16941f982e68c13170c40c45db8c8224342ed86a88b8b083408e453d8f5a1ebc128452787360e7c5c442f585ee0bd45d44511921e2efa277c3d92751139e30e8c0e89471b740a3899f14b6382a211c11508ba537c37d94da86cb0c141b243fb8c3a04541e0d43b08b9047e08a845d023e)) (q (ReplayFast.packedGroup 6 0x2f406c43d58ebe12ec0fb83f9105a1b6457a87c707aa0ffca0980050aba2304a1b8121132e24ba1ffc7d317390f563bf842d03ee0fe450b8d3d0fa6358ca09874f020201841d6933306c723046c643159a6649d46bd42cb8202504c385429792e6001213cd4771b31093631f836283e31234338866f03e1092e4f18b14842f3e0476f81871efd07c69168013002a19d20cdc19b00c1023e0478197031212220f2c5f10ca907462588808833b19040ea861b0f5653f404b89551352190c32b86d309aa07c20a1c21304322b9a09ec47d2a1211ea090c78721a21c3c3bb877b1ab103ee07d803280a700cc044805302420ef4a6283e30d21048ea2684ee80a700cca37808880671324019889d024625240294123913a16cc3e7826101b5014e44e87bf0b661f3c06d87c7054a10443d8812329ba206c02987e701a2314405a8a3280a7014c061c4c90065014e0618217085e014c1dd813c81872274264814301860edc019c1250065030e1528143072210cc3df8123033a1c6ca6e803310360eec30987b10f5a041c0618547241e1f9c17687d104620662061c10729ba206c309840108220794417887301861fec36586210fce26043de40c3820e537440d8613080207944178873105621843ad85c30186349c19e880508ba0f541e9920304ce09c474382cb0495050e219813d899249fc15240e7881628ba04fc5cd038900ce152803301b61eb444e841b29ba1eb43f3809f10d212f41de80d10fa2211412587b1049a22241d08fa918be3eca04fc7e729ba206c2088845024603ec1ff87bf0fa21ec411888810ff61884a6587bd0d821d44a49887510ba5124901824a80672274152831502fa036ca6e8033052e03543fd885b108a206c3f8860b004210cc3df85b30212109c2ea87e7016a1014110882b106220bc3fc891711a622dc3fa85ab08ba22243d783a30b86039c0e884b10c7204ec0a1813d0f8a3a5438286ff01ae1854a7686c1099e11ac13c809e8c2b1d443d145d581aa0c3c3c9809b069217521cacdb505e50a5e06d8315006653742088845103603ec09187bf063a0e5408384010c2652c4417887306761d443c987bd0fce188450187fa80675374208817d2916151c14b884504961f9c07d81230fa21efc18e8395020e00cc3d845478c460abc029429781aa1044a4594dd108a206c12587f10ff6008421982af0c161efc0689343089e1f9c08480b505da151c3d88277052e09343608f83069253b218ac17d01b607dc44e82a508220c54029948b0c4651ec07d87531aca39bc0098d952652096488087b0862b480c0fb8889062913e6054855083ff07fc083942082c710dc632820702c613e22ffca21097112762ff861509391fae914922a83031fac0c38181204d1fae82f819320411f8e3e787d719311cb639690a28ce704cc2a89406846b19a411a428385c20a0c172453d8a7a19ca3eec9c7137609ac4df471fa2521c7c89541e9886a23420ccc3ff033207a23e8c81b016a1efa3e0c28704651dae3d582228ebb078c52a47438b86362a388cba304322bea0f1c1e3009a46c2383c0b5169d1c06630877918d91bae58187c716091b9606d87e30f9e2eb2371c61d147e3402369c64f0b151b0e9ab86548d3f1ef490382fb0dc90cae2e486eb065651122eac7ad0ff6170ca6e881b0ebe17544e08a308cf71b8c36946799dfe3fcc1338fec8cc3441c13390e8893b12747b44647a1d651f47b2449d8bfe185424e8f608c2b12a4323422580f20e3c11294248bff3d948be84a122d517f62f393b08bdb0f244bc808e8ba3156c52345bd913e44fa2c0c151044515be81981dd1f55158e2b78571210d15361ec8e108a8b41940c0902a829722bc3bd814a8337264c0cd452d834a418a0cdca4d0a5a06040cd90628a5b3cb40c28f0e8a471a4c3e04513a792474422b450ba94a142c25284971ec1142e7ad849f22ad10a606e942d0851115ea34847b0e2e281a226c5e926010dee1bd949e880726945154399874616f21c9c3ad26650b1e083820d1c7907c63208456829b288c71240db81b62fc441f8007163e11345f7856d012e1f4c5d440db88ba20fc2268bef0c361eac0038b1f0c82075406d8ba929fa532c51288371136148202dc14d107e11345f7861b000e016c58f414d907e001c58f844d17de172404b81f081b3230422e4007907e02cc57080d90732142c22e80b315c220fc0f88007299e00145cb8751029a2d5459d88b5116505360f88bf10f4e02cc57094cf172e142c22e80070802100ca0b8b3b16da0e4c988896f10160b1c0a6450b81662b8441f863f0b9a1954003832d107e185c0f880b315c2120437a8bef17b618645e3891516aa10343ae85cd282e4fcc59d8e1516da2e5c1c9824d063a443c3ee879510de21e4285440381662b8441f840301b32c0408a8bf108ba120406c440383e202cc570800708062f6c4588b97299e0e62201cbf101662b840f8840308ba1ddc86887c70f0e533c5f74403918220fa059c0b3073311345f742638a5e14dc09a421fa6661172059c0b303e3036c5d440b383e21174003814104c616ec1d68bf1085a05f40fb8399266602cc1068b970f0e05d45808695043d0e6608081071aca2c02059c411107e10bc22882ed1676001c0f8845d075a2fc4216861b29961b0400287512666083458093f9145a) (ReplayFast.packedGroup 6 0x3624735810904420f3c1e58cfd01562e2c304863b1b0502ae1f88d1b23560bb41878d971d02360a04bc949012e048202ec75f035201740ce8b1280bb1d7c0d480050ea220bc466882b235e01f400b8af500ba03540558c2d1b161d0c084860f0a9217743b181e2815706a402e882b235e01f43e789491716385c03094dd185101763af81a913520014346805d105e209c41591af00fa005c60d8d3f017a385c69b8b8b0f9e2e0ca6e8d33195a001c1da94e1059604cc3b783290e8e02aa0f1c949171506a65de81a9039a017441591af0f8e34f46468949084d06a60e6882f104e1d7c32081e30cae196430b81a883c71d7c02e81cd105e209c0f181a911822ef409089490f8e34f20d4c5a90ebe53f409d807d002e2bd42e994e30b222e2c86883a30ef206a40848d8a83c71d7c415805d29fa04ec32088d30caa185c0f18bbd0242117453a89491a69078e3af86410caa185c50581e30d860d5c10bd3af0835078e3af94e30c82195430b8a611d7e078c157852083c7005c11980d11f361e6c7d041cd80fa2b5202ec05d0b5503663e780da812f23043af405da94e025c3af832d105e209c03e801700ba0b2c09980d90dea04be134902c81b30cb403e801702661d7c16589a9000a1044a1994dd0c361b5c36694e10ede018409c83290e8e0eb405585d3046603447c687951f0d02ae3af841113521b5c30d86cd027201f4a6e8061286610bc05585a9039902ae31f859d25b20894915405d812e10bc3af801715ea10044178873104e20ac8d7807d0c2e04bc3d589a9000a1044a1994dd0d821b343a88061075a041c19d833d063627340f180d90c7e0ac4297873500ba0fdc30080ab0971036600b8af5177a036411882e918f5036664f8cbf01b231ca0f1c07d29ba01843af9433000a16a42ae81cd835206bc09d807f00fa537403080170466034410b412f8ebe185c00b8af5105e209c41591af00fa30ac08383ad025e1904a7e8e790ca904be6cd8c8d00fa30ac3af80bd06c5025e04b8b8b063a005c57a8401065a20bc439875f00fa0e5c458812f05960a5c6c4412f812e2e2c3af832d105e21cc413882b10f201f400b8af50c2e0734030810705e6261c3a880051b1a18fc2e4852f2362078c3ae876d0b3e04bc333841b114e230a0e6d4dd0a3a131c9648c8d118e363204bcb8b0ebe20bc439882b10f201f400b8af511621d641798061184e147426392c917fa231c22e407d8ebe01f404b88c1090217344a583f906c22e2c0e683bd11ea3afc868877904f1073604b894b07f21d7c24088c103990d8621783bb27e6058462483db039253bc1c2409780fa025ca678293977a1324a0d41cd8dea09a48674097839a2e2c03e875f002e2bd409083f9012e443422e89130992361a0e6c36100fa1d7c2198097298a34ec3eb8d3c80fb01f40e68b77077a026c1878b48839b01f43af832d039a0fe414988c10902347437a90ce852701f40e683f91692151ca8041cd8ebe005c57a894b055e05648868cfb1716244c67c407d8ebe005c57a81cd050e01f41868293065a0eac1fc894b012e131c0ac94fd221a11743e080d1171604ec68e86f512260e5c3bd8dfd09ee345a1d5cb2f05260a1c3af801715ea27141d5823317661474a5d43ab85260eac118875f0a7e0cb41438f9307760482149c75f05260fe41b0853f850e005c31f85cd103e1f041ffc0d11f390d861fc8b7712920482149c433298a2dda03ec09b077a2ddc3af809b07762e2c1de8391002e2bd4202831d00fa08c41b083f91162048431f88c10902173440f8d8904d235ec364829286c31d7c04d83bd050e005c219894b012e131c320910d0dea09a408886590f8203440138a5d1f4d01f61dd8b8b0ebe005c57a807d198222c448983f91296330a03ec6170b9e4434460853f18e61acc661401780fa103c1b093f307fe30b4a56807d07fe30b400b94dd0f9e30a21ffc3ff294e2ef403e8361085e1d7ca09810100420fe4207842d0baa117499b93328bab2ef43af80170c4e18fc0a7821d0f9e365a1ffc07d00422c4a1b0c01700fa1d7c01083f9024218fc10e836128e2323a1b0c01700fa1d7c01083f9024218fc10e8a610b9217342d48b8b2826040421283611b3630b46c587570c1a0e8c09f88190352177473a882486c32e2c212801700fa1d7c01083f9024218fc10e8a610b9a16a4a0981010c7a2064a56421d9a72289203ed103002e0d846b087ff10c9005e00b83f9004250a200bd103173a103c2d5948b16c21d7c2d5840f2916087403e8017177901f630e8835132e1964a3c845d00fa174a00bc0210b5608741878b1305da2ec400b8848843b008458985d5081e1d7c228842f171618745de83ff043a230409043ff87fe1f1c6bf43ff87fe12c422a87091012521c22e45d58b56103ca458b608b5752bc5dc45799fb21b8c82c4547885e0482267c7e525890876a3d841d08a2026c2178e6f17164a2c10e44c98f9e51da25ec7a5077e3c92244c6e104850b5e16b91de88d70c5c0188318884f385c5c5441b88361e6c3c79192883746843ca919087ab338ca198b82800f50fc1ea875f01b207dc1fc8b49282e50cc5b080070af22ec21ffc7c71b050f563af80d90fa61f3c4328ced2866358206cc75f0f8e2eec3e984bb03ee0fe41ea883901b201845ce94cf0902048206cc1f707f2))) (q (q (ReplayFast.packedGroup 6 0xcbc21a8b888a9301945d680d128660daa280cba300ca16a431f845d0a562eb43d386411622073c5d0862b0eee0bcc569811515e6089430787c70aee2eac46a88cb110a1e7c2588b75173e480437242f380ca18fc22e8bad0eee14ac3208b11085a1e9c0e78ba10c560504400820d0f9e389457980db11aa23748ff8841123a1adc3e283390a021ffc442860b173d001e055800705e622aa29cc40d27e50c563a891b1015900ae0158065036e070c1e0927d13c20c5422e452388262232287d0b9218e125c85844ad844a42da015c50f24fa070c0db802b095a1172287c065036e070c1e0d43b0453179c32f8c7508e506f63e38b20823f120437a402b8782143c08f81b7038606f4374802b08c2152457d85390452148c573454984520d64055854909ee40f22a4c1dd09ee3eda2a3c22901560d661ac8b188a7f40fc0ee8fb88a7314e427b8c468a7313dc1ac4523815641e48e98896841f083c596402b80ca070c0de86172822019430b83c1038606f4021940f0c2e00aa28cc65900c9145603285138cbe50ea0f2c5e903c90f0603286192876070c0db83c108ba143c8e984b3192d0f0628981c300ca1864287811f037a0f045738b170ada49f411284b314f1144e032811f03861964a78851d0b01143e03281c312aa0ce217acb2d05ea2d7a091c3e507b2048a256c8bf20c9001e2568006894f129c00340818102001a285c50f000d13de2df8006894b129400344a98952001a264c5b9000d12ce2db8006894316b4003449f8942001a24dc49f000d126624d8006892f126400343f9892e001a1f8c42b07f10f3e31b83f0864b18ec1e74315864a0c5224ec4170a2510a631d8428890b08344f944698256176a232c27b11e509f6185827c865718fc1954455836a1742101c3e104050d961b2806488a709a4a304427a9ba152a1fcc633146d0fc60e784b287ab18d444343cf885627c213ec43504f90f2e0dc8538875749f41434395802a235a1c9c31f16410e1e31d822086c717040034361841a041c212813f06c2175c2324361875a0e543168791128d08be903822f0f710d6657d820f17450cf6582820f17590cee5d0820f15f10c962b190810aea464a18dc1dd15890c5683e916f0ae645d20cbc19701b50c1631f86c285d32ccc37c8b3e82d327d45ef40b382fa05a40a7840f29161f3c059416988ba1df40a7802106b205d40a481410c3a1e1c3e787c70b760e8c06d831f210641dc3c687ff1cde1a540b4414980420d640ba845d029e05040a482e908ba008406d805f01da1e1c28b8fd485d3498441d91ff107a1fdc31b93f9015e504c18282e90e3a1c9438d8101032e505c5ac8b3f293a2e1c09688bb17bd0c165eb82f78a2a001a174c2e917ad0bce30588a485d314242f0857a82931f3c22e802106b205d43c3814901b6017c076414f95ca1f3c57282e900c2008430e8ac701b6017c0a78acd15b2115422e42e995ca1f3c17982e918750bce06d8ad100c218740a7845d0042017c9f691a7081e10bc22882ed15962b9443d8acc85d3018461b94dd13910b2e39d80db08a61c7c4bd42c78b2a16641b442b18d5e01ec31f9216854b0ecc50f4297965a1f4c59f429383a607540a1c14316220834579419792a226f437e8b708307072c0bc8060816f02dc0c18196833707140cd41638792058c1e34185885e0f1205bc0b713a606140c78f08850f0c1400341918a32001a0c1c183032206347854279a372148c23e42698c360192119c00324724f24269861e80b7514402d4037806e001a112c485000d0886212813f058d079ea5e90ca83c716ec3d441cd8a2e1172065d1b3040e26cc065800f130906a640f8064825f190403240cb9902275c0654125898e0192090c7c7167900ce5058032823b243403240ff92b6257a041c083000d03ee24e80068187142c00340bd81fe001a055c469000d019644e8033818610bc03283b70066105422740978afe17742be4065913a049406d803300be03ec019812501b616cc3e382a50c521b1c217806480fb001c04c8a5880cb019493f405d8b8e001e88180071739016e9048132802f102c21986411c72282ca7e948b12924d3a003c75f000e0fe40ce94a8800f1d7c003819d002e131c14940178ebe001c0ce8bbb00fa001c02e801715ea079c11982af0fae016a03ec09700ba005c57a80bd0ebe001ca7e864100fa018453085d329c616445c5934121a1025e04b875f000e0674a7e843303aa017403e801715ea30ac6c48221023a33f405782af0c0a365c68d8cc9076a0bdc8548099214626bc4a1897e812f1d7c003819d00fa005c37a82cb026604ba003c0ab000e53742d540079626001c3af81cd0156048400289a9012e017400b8af527d20c5438d86130db228a41ea412181561d7c0a88287039a025c02e801715ea048418a8613145234fc3e783d4824302ac0a88b13000f2ef40038bae820b041c1c940ab839a017400b8af501560c945dd40ab96ee025e04b8b1300fa02ac56a8bbd085a18f43af80050ec226a402e801715ea048408482210b8a290c3048b8b020a53740a8867b070e33ea082c75f002e08cca199417020a1f3c66341218ebe017400b8af5035235ec36c8cf9286604820d4d4dd02431f3c6c340ab812e2c4c03e8ad5002e2bd402e80ab017b21345d940ab80ba01f400b8af51856) (ReplayFast.packedGroup 6 0x13e601084f90d961acc34a88028d670c1c03244f980ca0bd430e8a7d00420f24408412b80ca01a430e82f514fa190401093f712161d941ec80f50cea155432a84f902561acc188831905ba0b6439a851d0d6e1b0c36486cb966a02ac59846c980c2020c1788811077e0de47768f771e6a3dcc14884c50f86340a361c3c9226d1ade15280608d67008403291f300d20f242e28803054a1aca27cd3f707c20f64320861d0eca242c0ea86a909f223ea2aad2430aaa11a20d1c1a3223206847a141a3833e068c7a2467587620192034c06900d64cac475890a80d31904969820700d20f6471b42f580ca0bd4a19802106710bd620c87a50d4e00848d380c100c2149c17a88330c3a4694320867500620c5c1e386b381063d0a353c021052d0bd6010803108860bd4a19833886030bd418080da8d2300841e3467593464cac10246638186276c07d465f8c324d5232dd16322e20fe48c0464b9e1240dc24c90348c5b18b48574643a26a44e424c8f4e89eb01749f640a18c3203ac05480a109e918e694a923109e918d630b80648c673c8c789817f1e0d18be98594248c5b3cac24c90b48c573c9c24d90ac8c531d643d1456187923e4a27dc4ff09f63f7a23aca010ac2199423a80132455189e8a19137094a3d4a2ecc4a521610f4e84281872195078e0418f64820b08340a086370b76041408383ad03c617641e988250f1e4b6a311c23508351886a12936d27ea477a30ac4b3274d18468348f1b04ce41b2307d0031dfe1264802460d886a484c7fa92b28c1346042528f708bfb3dc48c6849f22e117a67b89163094e46322f0d17522ce12647bb45d78206052c76941118c82030c07d93ef0bae04422eed1451eae126c89f44758cce11d425c45db929209a419c45d7a47211e49e28693276d08a603285cd02c20ee411481c88b3b17942f3859c8bab430485883f92171085e10b922a8ba31874032459da5361672268c2250a0d025e11284c9012d1026043809a8687018451c94dd13cd0926043938d04910a863ee840905410cbe13d843523862852011c309086209ec20684d1065e008c95091d905660d0ca2541f585de07d22e3c3d9263507d611890e081cb03940fa893b13211716325865a8b83402c25390028b7f045422e45bd9dfe3bb47b2851d1151165e05285968b5b16b479745b991de0d922dbd36d018516ae11285ab1ad116ce8c9849722cd16be287804d115916b68588499217116ae0558d668b2f135c25c457fa59217f431f836927710cee19d8b168a0b147403244cd8c7e187a075c0ed01d601c4a7e44c7801211fa215c5bb2141101e1da80831ea50f5e7ba9185093645ca082c20d02090d9e391872923310c3e18e949906cd0c363b4830d227615d48a5430d8ae216f213bc4c90c5d063e79290a7031e416a0c5c18b2106061c7b7418ba1a206840c58f1c81bf037c5b74087861a0f5c13b808716e109de1eb8065061a2f5c5f989a9033a537439a80ed136e2f2c2859006810f10ac1eb8065061e0c341768b59167e09dc5e584c70a3a03b44db808714d611741129004810f019430c8087013250ec93e40878fbe2cfc0328679089a021a13bc277080e0194308850b09621b242668b0527f202bc3aa442b97ae0f5e3e3830d085607dc07683d700ca14145b28b6316de142c30d841113521cc439a86cd200e460c28187c322d6461c35581388a0b10ac31e842d03ee0f5c187830d05da14145ea8bc916ae0e4c2bf4505861a10ac0fb80ed07ae01944d487310e6a36445998505013201842cb859981063dca282c0650a0a19622cbc083076a3bfc7a987c305923ddc99e8f3c8a0b019430d943b299e173c22e8b8f01c22f32215c3d700ca0c3c18682ed0f8e14142158b15162e2c84285870913521cc439a9182885710ac0328a0b033a035c5ea8bc916ae18e42bfc7090a16219a282c06516de067458544cd8d921844282885f09990f5e032830f061a0bb4a6e8619098e147432b80650c7e11743e38b570eee0f5a2bec7c716dd15ee3e38bd48aef1ddc22e456f8f8e2d621ebcb6f17aa0e4c1eb456396421f1c59140df96ce2bb45b180df168115265ee80850dea40b2043c9cb2702021c43b4505880a5302280c6a7296d11b62b7826526c10bce2368065175a0bcc28285010f8e15245d545058672019423682f30a0a2b4c2e7854992ba1b92282c2f30a922bcc032863f08ba2eb43bb8641162218ac0a085bb041a176406a8b7485e711b403285f1015e1b9428e82f317460ce436e8147278e1962179c6e508da019431f845d175a0bcc569811515e61f1c2948bab24022dd2236c46d0a0a1b92266c0b50d921332236c6e5173e1524579861300ca18fc22e8bad0eee2e84258864116221e9c0e7862b08da2e8c29585af110a2354112857688db0ce4032854915e6184c2368ad30b9e18fc22e8bad0eee2e84a198b47016a12cc1128fbb0b2e3f0a236c0650c822c445d6842d0c7e11742368b750a97035419c4549975a1f1c8f98baa8a0b2e7c032863f08ba2e843208b110a922e8c282864d0b9e2b4c112850b02821b7c1068af30d2a0ce22a4c0650c7e11741798ad306720454a1980d08a0b019431f845d175a1ddc3208b11085a2e842f28549022a2b4c0a085bb0a32143450b822516ea274428287c711ba1bdc3848bab11062d7c4cb866308ca)) (q (ReplayFast.packedGroup 6 0xe7c0fe820d0d0e2bac57c872b09620bbc1924215810e02bc032851d27f21a2c10a842f241e0aca10ac055010e085211bc97715e10596032851d00aa01840fd8083015e4fe457b820d04ea27b408383a9046e20940b2427580ca147402a8061015e4fe457b820d03f6020c345808723562e3409f839f03fb01740fe423790e220b45a580af27f22bdc0838a69059e259c11b41fb80ca14745988065015e4fe40d2c2891649015604380650136015413a851d07f607ec34583bb0f8e08dc9018481135206943c381cd0e5e1cac89682c5233d0ace3e38236851302d45744275810e019428e83fb00aa07ec345809b077607dc3e38237240612040768787039a405211bcbc9160602d45ab41fb80aa02bc0438065013600ac1dd83bd03ee50cca80840d282e0f9407682b3253a07ec38994a083f70194a0b81f7286608da02ac06503ee0154a19941703f608de11b89b683f7021c032809b077a01540fb941701da1474a8083e5081a0ad4a19802b077607ec2e08efe83f717342e78787039a2f7437a901a80ab021c032809b00560ef41fd851d03ee143401380d114ba01540d994a10b7a3eb41388fa48367021c04d83bb240612040768787039a3df202ac065010e026c1de83fb004e1474068802b1f5a01547718eef03f20b1477081b31dbe07ec5ad8b870f8e480c5c241fb813600ac1de8a5d1dca3bbc1dd8645066a1f0c7788ef30f0e12045314055810e019404d83fb0a3a03441de802714ba3eb402a8f9f1f220b141388b272406528202ac1f903f60154043806501360fec28e80d1077a009c52e8fad07760e4421d81cf0e3637d47d28fc704e22cfc5748b2b16522c9434e87c3080a0a2418742378f8e0e4a0ffc61b0d69078631b80dd096213420d7c96925f61f820d6cbbf16f22d8c0ff8bc8834b2efc06e8b62834714ac25084028317050c030416b827e10a20b4c0831e5d059602e81ae82c718ec106813f035a1d8a094c27b12820b82044cfff011104664e18f5081cb021c68c40cb844a45ba063c6170ab6153c2ac93ba8183062c868400780ca03047ff806117962f5c0039413025a2f7c30584b100422c8c30e8949173604fc06394790a1a10a4290805f16e1031e22e81750f0e073472383ce8183030402f80d88183252400380c70042032c0328fff00c218743e38bc916422e64059813f28f2143406040cb97ae1f1c5ea80c79cde026c038c08701b1001e0038197010e026c73780c700e215ec5eb407180ca021c04d8e6f0722504c09680cb17e62f7c0388b3e81971c242be40c7977e26e45e5400780ca504c096805f01b605a41748007177e1be45e5400780ca3ffc03080db27f202bca098101000d0306258842909862dba034c0651ffe01840348213142e2e8c59682f3173e019420a93f7015e139c0808fff00c218740608656800f064400340c18a1a001a038c75700ca139c7ff8061013224c404180ab1e960d247ae4069801e011e2758b10800f170c0418006801f01941d8800f0a3a34e40108222801f0084007806501821874211400f80ca011c27381190b6210549fb8061004201a403880c701ca032c01888bd017e003c96980d7298604a484e8f23031a15e2094c95b1e4a425482d826b16562cfc406835f13aa42aa007c03100d2008400780770252256c7ed909505822c9c1358f248253008407f909c81970394063807100d2011c27381290b6210549fb861d00c200840e983070196033c4c8909d1c923c8c05281a51b5d0396063807100d2011c27381290b6210549fb861d00c200840e982f5060e032c67380cf1322068c48680a507d2162a063c0470b621a42038c04709ce04a408c85b1082a4fdc320802100e2039418880bf018e058c023841527ee139c08c8021025216c403880e506220bd41768069046e0182095c1cd21a101c6010846a808f0784095807100c20084032861d00d205ac00580c529d2011c680820907920594010909d06220b6432e94a082d70194034861d03c204ac038806100421a8c1df8237239e032c3c5880f041205ac95591a4846f00843538527257e0aa484e41e1825601c4010823700ca09d459681e1060e00c459382f901b62cfca1987cd16790c1e64e878b11450786010823729d2078213ac0af004209c413a8307018a1582183c6a3077e177a11bc07100c200840328069046e10643da84bd07360e7211bc06500d2187409580710042473c64e88a30872119497882ed0fd616b20f0c06102ef020c401412b80ca242c9fb83d91066032c07a855500d201c418380e3891e16b2063c61d07d20f8435491a480e3019401082f500e2327443582ed0c3a119421c864100d2032c45187eb19ce0f8407181d30caa031c22e94e30b1649342ff40c780c2031c0bb81e109fa4bc41e4864b032604aa0bbc56d0ba504ae7a6822508862e82063c43d143d01c603882f500ca032c034861d0c820184010820911461d943d291a51a020c448e79457077e05dc96285c9034501c617a8065019601a430e8061004201c4673812b03d64bc411b80c707923d2c0c99034846f01840b2c0210549032e30e86410f31031e095806500d20bd401084670d2a031c27c80cb29c60efca4f911b05b2228a065c991086e0dd4486911b05b20c42063c61d0c82031c22c84d70d4603d40b2823701951a5601083c90c4d) (ReplayFast.packedGroup 6 0x1ec958801125ea0e9c03286ad0112469c0b08060817f01940449417079200c401c807b2562106471b801103a60fbc3d583e918de08841c480bf0192031497a84fd00c2437c0efcbdd040101ee0328089282e004412a83a7077e01ec01c803103be085419c403980ca106430e91a500ca00440448039001201ec03b88df04c61724239403980ca00e4318422184f60b7c1fb8003045100e60328011282e022420c81d3001a005429b80f7023603d41108038845324fc111422180ca18fc35686af0b4d00e613d92f5086a1afc197853d0ed61b6c185803882c3058422e421f831a1802008d4170672004403280890131085603280890981077e22e81750f0e0c320b0c517144e41da008c06501120044a0b83c3074e08f4a1981610a42189a0b0c0650832077c427827880230584a74806502c2022410a9417079228b400842159aca058603284190c3a08548d2411982c201c203fc07f023108560328215018a20ca10ac0650112505c1e480110616505c111401180ca106430e81f3017e074c13d84350d7e022417182e100220e2c1c283ef064e0cbc44980750656509a100cddb1cc107fe112845c8233046478c418f8fc632520c6c075246101fe03f81a1131d01fe03f818f031a14b20c8c6d7086a1afc2b585a5252d05860c880da82933d1c89184a92249047e0b482ff01b5014e0fe811f0292230428f8525028e014c4ab414982c2052403285cd07f650ec289809f039216741148781026e48aa0a4c161029201920fed45f00c9014e02983bb0492026a08fc0651182047a0e0d20703fe19ec290411f83820ee408f41c18382173498341c18b9a05841e04071979601c45bc81fd173e001c57b8211162a01943e387cf1792036c06a9433010e2f045a591ab080a2e34242806102c70ef4204407180e207f45cf407182c601840e08211162a2f2c4c580708383084458a806502c601841068af70c3a2f2c0e087cf28f2035c06d41c184222c54032816300c2083457b8bcb016601c65c687c7085e01c45e4416384222c5403281631782173c5e5820108ba1f1c5e494cf0cb22e3406b831d072e2efc0e080da840301945e584810401058e10a8b8d299e0eec0b18bc8842b08545e487c717950856032848107f611744898af684232f2c0fe8b9f00ca0674100c7c7179107f63e98bca83f7021c3dd94fc83c31ddc59f41d18eee2f5a0d6c48100c905a60828169168d0416070845d0ade2d5c5ac810500e310440388450822b2304032410596b210cc58480650c7e1f1c3e78b5701b6035c51240e182d22d1c0828b43022a2d3c5ac8949035a2d14218843316822c240708b24835b04145a18071268505ae0438450822b05a45a38105168603540b54105820a2b2c08a8aeb00ca15bc5ab94cf033a2d145ac8b0912261f3c5a780db0b9e015432c4105820a05ae2b78b56820b0194002819d16b22c2408287cf15d6036c3ff93f92826035ca74840928ae239c32c41058802019408287c7161206745ab41698fa62d620b1c409059905262e683c08247172c8f040d780ca147402a806103ee05a40a480d727f2017c00389b7024602cc31f88c1045a08da091cb8f01ba2d7206bc1690292035c032851d00aa01840b1820d0246021c4368aed282e522c0138a1a82d3019428e805500c2058c1068123010e143421789492a021144907840f16062bdc57c8aef12522baa0a4c0650a3a01540308163041a14340a48b0515ee2be4578863d085a12c409f8201107a1fdc284870915da480c375414982d2058c032851d00aa018404381f70a1a103c9fc941300be001c2288045084e03b420f814911822f7437a88df25563f4c47581871e010526030845d0c6e05041008149107a2e3c5c68b5d0fee07820b4c0650a3a01540308163041a07dc0b2816900be0afc076863f08ba05d440b416980ca147402a806102c608340b281e50662048c043850d160a2bdc57c8af10c7a10b4258813f040220f43fb85070a120894384845d15da18fc460941729161a1c04280d107c219cc7c3416589920d8c22e863f11820afc57d41638246058c03281650a3a0ffa0b2c16300ca147402a8061010e18742079413000e340404d845102024b141c8841f1182087a0b1c0650a3a0154030850d0132058c02f8169034d058ea0b80650a3a0154a1980610a1a058c0d6826103a1058e032851d00aa018428681a7010650cc043816282571e1c095412380aa026403280af27f2147402a8061010e14340b2840d03f6048c1068451160a2bdc57c8aed085e12c4384816b15e1048e0fd80650a3a143409181a683f710340fb923d13d21cbc01141d183a22f5c5c38b0517e60e1c5cd41ad835a2bda0e8c63d042a07442658af916f608845ea41d195da2dbc1108b5a834f2cc45998b3f164e20340e8412380ca50cc9fc851d00aa01840fb81fb03fa048c5c38b0517e608444d8412383f607f4032851d00aa01849fc9433034e020c04381f70a1a54042178123042a4b3c09f8f1a846f1f1c18f4215971e132c5ae41fd881a07dc218825f0e5e27a20d3c40d15ee2f2c0d68b79034e48f413e8b8c83f7019428e805500c2020c043943327f2058e8d581fb01062f5c5828b9b073e01740b141fb80ba1f1c1cc8b9882cb019405793f90a3a015403080870a1a1a2c0fd808302ca08548d58237027e)))) (q (q (q (ReplayFast.packedGroup 6 0x4fd4376936d284a1a64842900f00de46741af80f3013a094a014d2d922223b1c26884cd091e2384842919d06be018c4288855246e4b2c263856d046e160c1108c9b09d24f248278fc521e2208401486810cca08e4915832d11bd131e26888e1233a4b64888848f210a018c42b8807098e156c425904e89a34b64888811b1d8e4634254918109a613448ce84d727ea11742b9908489af3b1c2b682370c021654842835f00c621549658c9b0f22413c95b919a88eb3b247639163069f295c11b8475027a002c004922b0926199423c8553069d134608d84d30c5d11d623a87ee898f48b4263848c899b080c10a82b3245a131e33284c6890b058411484d3090a11a42c184c3a45a123400a9098890312048b14423884631f207ac05d02fa464c8ba93271eee126424d9167230e058486881870326421c82a84550ab6013407a834111f513067bb849f22e912f62548f7689434b8ca13449787921b9c1e344898c6a046c9ee446d88da4492242c6350452153c2344481a2e212647b844419b3e02ac6d04129a5b204a221fc441087e428a239d0b3215a140c7ee44438b5a110c01b446d9e8e127c890446b88f211ec3348667001a14ec000c22902c2002c00484b9000211a630081f300cf0f840334453990a1f1c643444d8dba28f40a3443d8e4e11f2213c5330ba5108e0059484883f16fc0e6815906b910668c2916507f245ca20ac8c3001623ea202c1d504aa081c03a86ed08724d2c2c443fb87f63cba0fcc1f90c21100e88f9125094e3d1a200c01f03350996574890304c90fee86384a72161093e127823d14ad093e23c846108f6199412780fa874f142c03843a18eee2b920a1c14314690d763bb833c84cb083c63841c7844a2cca035c23700d505568a38497226d010610180410a3101be888900f05924662035c11b03e50106192811b0a4100f601e8203046e01ac03783a7007f179c0f9403d82aa0fec0158203012a00f401f8053038e010481d82650b3644f2132d1370492451c85491530a824d843804041840600ac04a803f038e00f41248053008205541fd83a1265a166c2008403080a10549238265189a313c1ae85412325105620a846d131110568f48b3503ba15047df4405849242c48b3853f220a0d745784403a0aa40cc1ae8265165510061248fa5205e491c20081dd2121100687690e70a8243d41ae8c60874300ac01f803d0492014c0aa83fb040616bc8ab916f208a3ef42a081dd189e0e8463043fb846e080c31a852f132a159c04a4155846e080c0aa8995267105569e4939d21d205549ce802b2279055611b939d008642e402983fb271e02540aa8607200a01b483e81f913fe441a1ffc4c500e1094e3f6885104a50fee005801301290fbe8a887a1232106c60d88ae685ef0bdc06d41d9823607648eb43a58a5e0e9219ec33d1645070627b8358819712cc0654065838201920fdc1fb00c905960b28064836706cc03243e58cbe0192050c0a100c90f3e905806487974e2c032409f813e0192088c11100c9031e0638064878315fc03243b987f601921d8c3c100c90ea6a798064874f11cc03243a5a70601921cfc4cd00c90e765328064862b0c5403240eb81d6019210ec21d00c90ac61588064816702cc032414f829e019200bc01700c90e6e5358064873315a403241e583ca0192198c33100c90c161828064872f1224032438d8da6019209ec13d00c90e1e1d28064869f1d7403243498ce60192126c24d00c906760ce8064865751e40324327889a0192121c24300c90c96a1d8064861f139c032430d8da20192183ca2500c90afe15f806485ff20dc03242f98796019217ac98300c9009e013806485bf46c403242d9a8260192167d4fd00c900160028064858b543403242b9a64a0192159c9ad00c90a267ff806484fb26a40324279a866019213ad3f700c909869fc806484bf2684032415982b2019212ad2d300c909264858064847b4b2403242098412019211bc63f00c908a632680648443172403242158b9e0192101c5cd00c9080632b806483e7195403241df8ca201920b0c64f00c9046e30c80648193459c7bb84a5230d0316032841308a650cc33f4089816a2bca03dc0650bd617cc32a806787d2019c03d844f25de376203dc07b0ed5019e03280670bd61eac044943b0b9e1bd403d876b10b24fcc5ee81cd1db9022603287ab0112018428e87d481130fa43d58083017e05ac062406787d21eac033816b0671019e03383e90f561daca6287d50112031650680da8113020c6ec407b8f5601ec043833880f70fa43d5807a80cf0224033800307de00549778203069e06fc2ae8e9881134cbc977820280f7114419c406780ca019c7ff807b0f560ce404483e9089e4bbc72d8e41030e3762044c06500ce285c7ff85eb03e6469402285d3071a163c0338a170bd607cc1a080c480cf01942f591a507d217e41fd806708d2046c2e4855b00f602245408a49018b376475284991d6902fe3d5833880f701943d5807a8113019403385c908ba17ac8d283e90bf211a43d5833908a2021c0c781411c81019e03285eb03e6469402283fb2556237c99780650f56019c03dc14f0b89019e3d586f503bd00e63008551057100c603380648023019430e8419234a019405f807b083209ec00884350e3218c2008c0650112505c1e480310072) (ReplayFast.packedGroup 6 0x1405841578672046c193815709e5054e08d832714b613cc0a986f5299e055e36e86e482a74f240738321093a0ce20a5c0170ba504ee0da85d28223461c7bb849b22e903f60438242815b03e49a88017015a080c2c7832b04d2046c91d847b259e00bc22d847b067210cc18180870162311436240b18dea2f741eb40ad81620c9c05640b181f24d4400b8269023627e423d847908b600244eb817b0cd219940dd81110f124bd44b081aa815b00c409d80f9002e02c405689d708e102c638b817b03aa04bc07e40ad81f200c40dd80b1036a16fc9a8801727920d4c05680050f0e052c868826503aa04bc0ab81530c024dfc2ee829523420ccc82a40ad8376005c07c93c9036a0d4c01880b126a202b467281aa815b02b4018847f001a00240bd81d5025e18049bf83d681634d4400b93c90162440403b92f50ce2199493c847f0c0204bc0bd413b81f24d4400b93c90912012498693dd14b6136c23f86690cca49e4018813b030a13a40978ce502ea0f2c0dd81b506a606ac2d19100835702b40a591a0830b005c23f9351279207541f683df011a05d422b868300ee06ec88080ad1d9d04ee00b847f2792080c2c583ed07be211c046845706aa01dc1e28811062a3b3a089c7ab100503e6927848f01850386a6e86c701a10326583820d15d1025ea1280c8802f085400b80f880fb1f4c569401780fa085404c8017012e044c0708143142e0f2401d8f5281c301f400b80970226038410a8099044206ac09d800508221d9c3e780db081206140b541ab8f8e005a09dc45d16422cf40a083b5020d044e0418b07042608345968ae905b215740028120812f005c04b8083038e067409040978442038410a80990276157408980970f3a3dd20bfc7d31741044e09782cf022504ee070813b00f9044e1038437078e03fc089413b842a0264110813b02fe0654083cf1b012f3ddc7a983790f0d005e070807d042a088459f808303c62c1410c820d175a2c8c0ce8bf3012e04ec0838b87002e0b3209dc21501323c3204bc2cf02762cfc1da8083044211742d481010356208c469809717ad078e59f83b50106088422e80e100fa16a40078a1716462e1c1098141175a0b64080855d035600144148bf3120e18a2070c07d042a026411081e308ba0e84070800f142e0a2c5918b8704262eb416c855d000a2fcc3ac8f74851708842bb40e184421174108807d043203843bb8bac84231ddc58240e180fa088422e828b0c6a1ddc0ce845d17e60b3415c82af024a14345eb80e10d160844258878f12210a2e3bb81d7960a0834591407d842a08840eb807d21a2078e22e81e101060e8203ec07d042a02640f1426d8bb243020f1c8e10b59075e10a80991e5d071e0418296834b0a4c6e141818c6a074c99089590c0201241be40d3810e1cfa03ec0d30442156403e800508ba156c16c82150686026431a8201025e069404381d7087a295c00f85630282078c04181c70301078e7878f17041a1bea0ebc07d044208542ac855b01a618d4100812f034a1024043800508ba0d0c04c82430e7e0e5c986936d139603840eb80832941075e7868f2f02fe075c97c80f50f1e3dd20ebc6331e220a2c77041a5800a11741a1809901b606940c78a0d0282020c78d41a581b60b640028343013205d44a4818f24e2283404181e31e5e3c3479a8f7505ee083419a8c5c81a70854110807d0686156c04c822900ce034c26f81d503ae08ec710817281a708842ac807d0ab6085404c9239034a034c205816b0a41034e10a809900fa08842ac80050ab60b6491c81a504da08a42a7863501a6148404380d72a0205ac1ee83df08d2108c15282cf00660dd435d80a91aaa03aa152c24b004e1ce2136c409089e103437886c5005d06961a1842f08664edc1e28175011d034e1e284090a4101f603e83390452153c2ac863512c60f2c3de8c7d07be002ca42846880fb156403e8339028e1b92063c311048501f610a807d0a960f2203ec215018e00ec03e8119228501f610a8099018e00ec030855b0ab201f41e580d280fb00ec91c930d00fa0ce20bbc7db1679034e0bb8f5280fb018404c827901a60694041807d1e1a3d544fd8ee6834b2ca45748071034a155a0eec1dd2285094e31583f9094a3ca2115c3c9054a190a0eed13707f244f207cc3430ff900be07c802f1ee2460424d917081f300bc7638f710bfa120412980f90456018207ccec700c6413c12990cb09c64c5407c831b1f8903e6101845d22e208947e281dd15f1018e033816104524f14026855b09c6134c4ee84690cd2018c07c82030a75094e865816104523b1c0be8193209e4f142ad84e309a6018c23442398a0a08ae0b082290406085423c847b0cd2199c005800d097214ec23442278a0a080c10a834108d5079e31a81f281e70b3c06b8562813b0894932408182c208a423d8479001619a4333845f00df12e42344063809a03e447d9446805f00a423385e900c63dc424783d3210a432c764802f02c208a423392d911c21014888919d0d4209ac894806f0a42020456381e700ea18e2040c2b3064a085433886650dda08bc0f3818e80df23848ce85050e6601c40309199015608543e18bde80c71824014405981ae0ce2014c4751d923dc496c91632222089c02c802904d60204178826d22524f24115851b29f20b7c8278fc5091a)) (q (ReplayFast.packedGroup 6 0x141413792b514964c2a000c0010a0a054a000c0650002025419c820308ba08541348a41013a030c20f8096813b08541348a410f56080c22e85bf045202742479425080a07c420f807106b202ac755409d842a09a452082790406117404e873507960f3ca70841f266a178204ec2030b7e034422e821508862e845d18af300e205a411280ab016a3ed204ac001040616fc10a808701ca10241de809503760b3c079816101ae027413c800501c2480c12594e104b6123401b8a67160d03ce2db873e813b10240dd80f280df06148604065800208541018065056648b426181b50cde004c72c822902c21414037406580ca080c04a845d042a06440b085050472290404e8e50832308540a993b908b60f2c0f141538002085408d81ad03e902560008215010e270411381f50d7101b6129862c80cb16b4000c203032249f410a850508c208a40e1840908ba06e42df8001040e019419e807106b20cec3d384b10c1602ac11291331d3e1e740d14065837206441148001040e086c101927d042a141423081c3081211742df81f704f201941e583cf29c24cd486887770d1601b2032c50508121cd485490b1217210fc2d540018002086c101819124fa0854282846102c2070c204845d037e16fc1f183d900ca1e1c11a8159086a03b404a92071bda48340a993d924ca08942398f97098a42ea0a9c07106b20cec5ee80ab044a456204ac1c308120ce40c887350d82080c0328787086a05641c083d90002086c10a850502c214340e1840908ba16fc3de82790ea2054c0388f9d012a12c419d415381da1a2c0a982c30fa61cac68741538496073c1324095840611742df82150b5201c47ce83590a5602ac276406587b20f8c0008203032249f40b081c3081206fc10a809502a60ce43de80650dae1dbc35889050699054e0c8816103860f640a9409587b206440b081c3012a054e90381dc812b054c33b866907ce0f6410d8203032249f410a850508c2058411481c3081211740dc85bf05161bcc3de9255128a095404a868b04961ddc0e790d104cb01c41ac833b07e21caa0a9c1c3081209b421c83e707b2086c101819124fa0854282846102c208a40e1840908ba06e42df83390f7a1d4492a84af012a1a2c12587a70eee073c868807106b20cec30580ab0345025603687771f9501b619e90d102a63e5a000c19102c2070c204872f00020f64013d207067100060c88505040616fc14580270d161ccc39786f7043608a40e1840908ba06e410a82070486073c21682930d4a0be43c182650e9619dc036800101290a4e3bb90d1233a01c41ac84bf0c160f52145c1c3081209b613c833884cb1e1c35287830e9a0e12121c5050496009a10dc203032214142df86e884331a6c1c94191832207de0e181dd88120ce20c8c2030386102422e85bf042a09a4100927d025e128c520813b03220d943a885d500e20cf419d83590f4e12c4112860b01563ab40d1413b82760e9c010419184d2085410084a3148204bc2fa820324fa070c204845d037216fc0fb81910f0e17541ae9186832349f413c826903ba0e2c53d9373240e4a8418882d10321077644581dc83ef09a410a820109462904101927d038610240dc81f704321d0439f81dd0f6e1b3a10cc269071629ec03692070f7a1b5ca70876f06520e2421a825c83ef080c17988a1025507760ee879d083107d6101845d03c607d420f87770ef603945cd41f58a0a07d404bc203099a025a0fac50504060ce407287870221078e101812b01ca0ce20dac4cd02f506ce0e68110835b128c100402180421f4c58b8ba1033a15ea08cc5b9079d00860fb8021023201c457c817f010e15ec13486c701c200142088169016a06ac106948b013601845b283bd11ca06cc10d81f5166506ae57c857b000a1d4413486c702d21444415882f235e21cc8e281ab171e04fc62a8061035a11720d5c08701ca46ac0308b330bc62dea010c50d0ba20cac010416b8ba20caa010c50d0356018408c817f004202ce207816b085e2c5c0598b8e83570e1c2df41938a621d141cc41859e5e126c85c417b84da3cba0b7c959019e09220b3c13311be003c9584063908e018a0abc505028634e411141538aea0894220905c81f316b407c8193032a3d4a09dc3a717ad043e6b88716809301240268248820310cc0ba40f9811e123c32585ad033e3c32073cdd71d86129c75140b1896a12dc128848b004902b60cb8bdd234501f67a9913d0936450a00ec01701f202b4058823702de059c087807d0ba200c4186801d049101f603e80f926a202c400b80ad0b1e05bc0b3810f027605b410193c9010a039c0a18f2e80fb03e49a880b10b1e005c056816f02ce043c09d8203279204040418ae502f60214073807c821f4f1422a8487009a19f422c8156820303e405880ad0406005c08093c902a62b940bd8bf5021e1f4c60280e7181105ee1e882d90b89054e0808b3502122ba416c829682773c34822849b209102c600b85d3011b054c00b80f9015a04ec9a881bb08ba14049e4808d299e039c058408d82b216fc28093c9011a107c132811107064402046d3c9257e0a5a00ec04909b611fc04686690039055ea3483e482a702b40a581bb002e03e4247813b26a2054c9dc845b005e1cdc1e582230a721b120a9d3c902a60d4c0ab9469079602c20abc04902ae) (ReplayFast.packedGroup 6 0xe600d8051008a009400085d30086074c0b0822900ce003402c8505007201a42d64051a3e60ce2021c1d302c208a40338505000248ac162866f0926165c20a4025802600943a98338804b006c00091eb0a960e5200dc00d00b2011c000850500c2014411481610036050c0128043011e08ec2348077002649342d6800125b2238403a809c80ef0144114802502c20164000850500c2010c11d8469011e011c918807725b223849ad809da3be0f1a03bc0590002006c0a1800d0b59010e000801b02860144006805901c500960008051002e174c29a9279008e01440008059002e174c2c2807f00861414030808f078e0f243ec8077004901fe29b842680ef014402382810bf6019c000888f0792105c19c401b80a20584114806700860164000850500c2074c0b781ef061e004c00d80a50c0217b42c3817280a3010c0068059008e1414000807700fe014418580bd01ce4b649fa80790b2a48ac11b866f0102174404e878b0b2e033c30080a307d20baa04ec5d103da48bc1ec83dd128a0baa040c14307f501460238059001a01dc03f80010a0a205402880e924de3a5c053843505c60dd40c1405180ee011c02c800d00fe2054028407f8e1a294c05e407780b214140cd404380b21414021819b0002007c11b8043001a016428283fb03e617440c54051903a02f2021c043091e003402c80010a0a018407c85ad07920136034818a80870124114806700864a840068059008e00042828061011e0134028873323be0f2496c830f028616b2028c4350002018411d8009103a07a42d383c904ae4f8429a830f01a20b9c11f8050809b00041e340498002052a021d2a10016016402380010086052c0b082290002141403085850b22023c11d84690972493433b866f0d7a1e1421a837705d5010e0068059000214140308043009202dc24a80bc809300240068059000201241bc92ce809302742c980bc80870164000850508010036006804d008608dc15f40438a0a00340008059008e24c4008804d01021744232845d008609d41ec82bf00921c84958807705d61ccc2e3404980b2003422e80010a0a0184026804914ae46e423e869313ca027c332866901061e0c13b40438002141403084c914ae011c4988011009a020402485d108ca074c3c581eb239e01ec958807f01c21ccc9f8804281c30db40834081809204f412483fd03350136282830d00ce08a49e2854f0301003600081430a0a0184006847b002e045422e84c9218d003602c80010286141491c8061009a00340b0801713b2290407080810a8a3cba070c3ed07be397c1aa8bdc801b0134004800d00021414030819b02f2007c0b88379046e0cc418281f30bd60d3a02cc0010131011e07080ed00021414030850d00e2016402380d704262d7c5d08bad096203743848429030e0ce413c91f325863bfa023c0e116162c8c2828047162e00040308087000e0984207809b08a22c341c8842f161e0c74142845d046e045411681bc80b3141403880e10ba2074c000806100b22c2c58b81451622021c0038261081e0b6404d8451161a2c8c0228391085e1c24587831d050a117411b811504c611a41868b1913ee02ac859414589d6016628280710002018406b814500b2054c5ac8bd716e20ecc14641538a0a01c406b87d3028b056c5d6405984f20162070c505028a01c4070815301ae26dc0aa831f0f9a056e2868b5f09962e820aac2790fa606ba0a9c0e10a0a01c4000806116162b9c0a98b110842055413c8169270e22420aac153043205120a9c0e10ac614140388ae70c262c5c258850d04f209f412589330645038628281450002062c06b8b0b162e26dc2b1870904d209e4070824b04863f1a0a2c0ed0a0a00040a2818b01ae2c2c58b8563164609a413c80e10e12092c1218f7a828b03b47f14137850e093c07d40e58282051422940658562485c03c838e8087000404383be80030004021405589661bb4a1292132326402c3bd8777173618844db404380aa01940728043284a141452b927d07f604dc20f84b3232504de03280e500861bb49fa825500aa48b4004936d24fa484c04380d702c61ce4a258615160d0156032845c8087019422e8043026e015403285bf0a1e054c065833a82a700ac204404381ca14140328055008611f43498622826f0564097805501ca141403287870a2e04dc0f38460826f16cc8ba405580ca01540ac845d020f1e1c28b810680ab019422e8055020e032c0e841078982464a02ac06501ca117428280550ee602f491c8235140211e40c987830d5a04dc9d3866b0ae2127c083405580ca039422e85bf160e2ccc57484b300aa083c25641378cc23d82093c071011302245a340f3895212f42b98f1a81cb000428c409f82ee0bca032c237040606a4032409d846e167c9af85a080cb019408a847908b6014c101899d08350196101823705fe019404e93af0dea014c101823701ca027c0ad94df06ae0d2a04fc16303fa14140328203013d03961fd84910a1d027e14481c10a8e457a04ec09d040602f4032809f02be125410b409f84060ee428a809f03921aac9158137077a0ce204ec203007a0ec40db81550f3a0fba04ac2ff067101961018237012a0bfc0324095874a0ea499580bc80cb080c1d281270c6a14bc2b28a7300a608dc248922b01ce0a1c009815f12ea))) (q (q (ReplayFast.packedGroup 6 0x2c24283011e66006c16784f4802b4b649ce80150d2e016200ad35b001200549b6823725b24e74150847f0162187c4218dd6811b4e7400b85d3279211bc2c44089a21209ac7b2407fa216449202cce6d1172231202ac05529a643841398f4680ab43947a982712235014631a801703bd01069d386110ae63ddc889826721e900ae00d802580021b9200dc001004a00ac00d94f48057010400d8025000200aa020c05100fe009402a82150082000447c8235241a03b40cb894917ba016480c40518082014203fc041299e014600d802500021e1c015c0ef032e453c3cb919e8037009402a8215008200041de83bb0056111c2248313003609a413e829f00a21a7a00dc3bd00aa0854000802507760104044801a805f1c74017401b8dea03bc00d402b80aa01fc0b08001077a0854015800504fa483c9eb94e10d1a0f9c128874700e61482015c0550002085401283bd077600ac0dd82cf011a03b4a5080590e2502363ef825b04b21994a708009000a11fc046407f80fe022602089e080ff0eec02081cd00aa00ac04b8110804b10c402a8215008200040128269299e001413e8411241e505ca62878729c2113c12f867b00561d1c1598051036601ce11484d508d101463c385d6804b10c402a8215008201fc25d8051282e531437a808902b20eec039860d02ba009498e81bf23a62f74867843b02fa3f2482980b92025009637a811b004a17dc4cd808d09c624dc0178bdd21e63f241488104811b1bd45ee808c804b08a437a8bdd004a046c04684d31d9e1802046d17322ca12647ba408980aa085421894c50dea01043c381cd17ba4682028c08900020bdc02840898112015410a8041011a023c2da86f4811f022402a8031042a023c205811706a1023e5ee9184811310c402a82150112531437a408980821e1c7fb8089039a462a044c055042a2f7203fc43100aa0854000852100fe103418491e104f60aec094802b018501fe00080550082085437885210d8a00bc93e84610cb501ce1ed8e4480ab010402a8089039a1e1c0008073005601fc20880910612065c077919e8113533c03fc00100f7036c03bc7d70f9e2fca039c0550056026a02ac04100021464290839d00e602f402a845c80e7010403980010a3214841dd83bd09c209f422e8077256e29cc0e294b7020d01de039804113c2106a039c04103924fd405e81cb08ba4adc25991470f3a464202dc0a705a603aa020c001008101664db83930f92036a028c02101b61f3c5eb4047802e009a010c02117ad00fe19585d28043008401f812f0016080413492648043002c028823d007e009c0438125033a0b3c21994e3004216449a180470ef22e3a028c03f001605fc0438125033a0ae4219802108ba18d49a18777008e07ec3c340478dea2f748c5403f8016000401f806102360cac000803f00c2046c013800b0686011c9328c33089a080201fcb17007e30043e98ba1035653742bd404b82360caa024c2690655011e000803f17f2018401385a9186a0d0c3e3852b11c630e438a9201183900fe01f800100c21ffc0a785c4807f002c33a817f02d602ca013c00b0a31006e0e680ac801b036c005c00d0002141403081c7001500360138025001a1414043801b0065009e006803f004e021c44a403f801a04bc17f8025007e00042828061001607540f981e5069218d437a808517ba40b40d0904c807f003c006400b801a003c00080990016021c01f804906720034a71822102c2021c39a80010a0a01841e583cf00b62904a7083c301f24dac047403f80021414030805d0016021c282803f008e049c3e9868a808f00fc0058735005e1414023923907fe3d62023c00b061609e40438505008e35c440193a725b201cc05e89fd04b9011e0058735007e02bc2a6811d001900fe00587331ed6375439a800d025e07542828eeb019a0344154829d06160ab44918efd007e09641bd937c807f3cec9d382c9164d00961f0807a801700940058027801a04bc04a400b801a04bc0ea800102c2002c2348027007e081400b9278807f0584006812f03aa002c23480250002009c03f800d025e14140308059002e174c93c94e301160f1c6b88131011d009e29a85310ba5002e0b08025001a141401f820900161cbc013400b8a0a0034012803f023a10dc0978205091e01c400080610e72137421194850016004c6408093044216b43888339088602ac13c80891dd100960068505006610cc22883e1004a006e00d803f81521aeca428738804b01c4219845107c24d0c15780d1025e0754000806103e6079431a8349010a02647858edf06c61c1c0b2401b801a0b3c0ea800102c2162c0a5400d808e003406b92030ac50036006802503c900360068059004a006c05e4039846e07ca00dc03f0072009400d800d00b2141400080e70102174405f8601046e48b41fd806911bd00fe01285ef007d00e601c804b0c6a00940f9404b802618d4012801b001a01642f782370aca000405e8081091a04b43a98a72807318d4012800d00b207cc11b922d0179009600b8025000200e40a181610452019c00d800d00b2011c2e9896b02624a8402585ad0002058496c844512fe016c4014025800200e40a180250036003402c8505002e16b4249800b29ad010e08c83388073005c01281610036011c02880450072492c05286850021) (ReplayFast.packedGroup 6 0x363d0803b007200f4134800b001a00a402b813b22d100f636e81470e8a002ca1387368077000401c803f007a00ec030403d8f2e00f401cc039007f0e442044039800217141d9836b007100ee900803a807b09a400590d102fa06240ca819f0402421c82a8f77025e4e2200cc17d01fe00f41118269046e0064100403d846e00e43e383ad0766002c01e83071a5d00f600582370bb6080201cc3b3175900be0a68a76805700ac030802f2402171201bca2708b900be01587e88033002c372400d88ba08940104003800600ac02c800d003200bc01b80fb017a1384271803d0072134c3b5803f15b2012c027839f1d66127c761404f81961172025cdd71ec20e7c0ff403f805e003400c876b000600ac02c803701f602f427084e3007a00e42698083034a3da41cf84c908b900f618c803d08d900e605e93c9111a104c09980851e1a412c24f9044806f0034017801900b2000c01b80bd09c2138c01c93c9007e0c5c18c8523002100fe01c803700b2003400180bd09c61384017801908da25c401e4039806e01640068003017a134c27184e1005e006408d803908ee214c23682a7009d00e618b83191896004201bc059001a000c07d402f801a009a00cc00d023600e402c800d00560d0c01f845c801b016401580030096030c0058a39006e000c02c804b0186014c00c800b00520034017831302a2020c6eb805501da183c3eb839280ab019c16784331bbe0e32006c00d1a7201da017c0030056016402580c3001628e400c800300b2012c02980c30b5a00a40418037005e00ce3e781d6805f375c03382cf00660e3416e84d5005e3dca01bc00d0185006600180590096030c00580370032054403d40538186002c02980370b02047a025c01700b200ac08d804b0016138c26984e10452018c9e4806700524c5403f80810632015411183c90c4a08ba040c88d0a9a0f7c209858b0792081c0a192be80ff012c270827d001601ea03cc0ff078e01f2025c04b005101ce1068afa80d71ddc4db40598056026200cc01901b5013e15b803d8c92036a00cc2fd02d100561b98101078d000e01e8003002a006496c93b51c7e021c155949b21160c4a00cd2d9007a4ed400a800304fa38fc043801b080e1f5200ac003002a00f400c800911fa0014043807a8033021c08d922d046e0cac0f985830032040c039401984fa01ea00ac003007a4ed400a800926b60164027801880b3002c069404fa5420b3c247839c80334d6c00d92d90066207438993ed136e020c4a88f72802b000c00d803d276a005496c8019009e00cc1fa871327da0e5c07781970b31013e96c835700ea47d499f866506e2091c07680a108660a8a00cc03d00060054120824529660d14332866705b248ac1ab94ab09e2002c96c803d276a1c4c00180330036006403f8689032e0cdc9f64003807a005496c93b5000638fc027802b11c2123c1c580ff0c4e014e00585810631013e00a803d00064b649da8e3f050e002c18c828700161602001c03d276a0054001922d091a00a4004866507560164123824500161bbc15582a9018a088a001c02b046e00f49da8003002a0f1c1e4804f091e16540b681d9010238144a7404f807a0f2419f83c7276a000c00a92d90236013c073828700b2002c02984350f96293c4a6935900f1013e1e48345068e0f1c9da811525b2238424b8053086e013c005831702ae0062027c0ed009e1c4c9f680831eb63cf47ba8f0d1e8e0b042a18b66809f2634188403da5b2120c027806b005623842478089007a20441e383c9092e014c21b80ed0cf24fb40418f35117239b418b920106710226035804f0b0608dc241811b007a0224100407f886201fc3b8855f01f9022696c846f091e0b3c08d800b12fe11a4039818d04fa19e40fc818e80ff4b643b882e505c247941f94079a5b201e403f930b03d20e3c1f5835680ff0a640c6828280f308dc03c8595043e207201ec03d013101ae035804e80a7014c21a849680b30a1c00583170602100a027d2d924fa50949fa8059005300ac0a54015823600549b6823704024d6c004936d046e4e7496c8029279208cc15e88fd0a360b7a014c04f26d900569ce92d9002a00a42378485009e50949fa805980821172027d2d9273a11bc242806a80530054269800327921a5c0279271048a005c13f82510d5600a411b839f12ea24f2014c017273a1174014801b068600fe04184c91ed100a652f800b0445005600a802900621a5c9e48c57002e0bd2018d39d25b2046c02b803127ea123c01f4057a84a238401fc23703bd00c6323811b005a4e9c126808e805b00ac00b803e80534b6408d84d9005200ac018808c80534e7496c80570c8e1b0401693a7095237640148059284a023a02cc4a9273a37641e04029858e4fd200ad39d25b20a8400a86c109c21364347802d0052013c12293c90daa005c1cf86ab00fe05249fa845d01e60222014d2d9273a016200ac01500520b2a047c0f308b900a6047939d25b238fc00588f100524f24027824511fa146c05d801709de0e6416f85ef0dda4fd422e87130416036c1d784c9038a4fb2014c08f11e2134c005939d08ce00a496c82a1023611bc73682b714ce0a3c04886ef05ca08dc30f860108fe165404592a08123036c3818b40811f4b649ce86650d2e48ac1ab846f1cda19b403c82e50596)) (q (ReplayFast.packedGroup 6 0x4cc8154019800600745f9802905fd003600080db002a0064006819d00ed0036001801b15ca2e6c1d1800900ba2c8c09f8425022a2f7c00e8bf302a2087458281d70056003200ec001059900665d6801580020362009c00103b500260e68008802309a417d400f8772284a006c1090799000e00080db001a002c01c812f0066000406d8011002a065c0098003002e146403b800b282e10bca48840f0002003c2fa85f30bca34e4495846527e1000e00882370016004c21785e505b200040978015032e2524207845101b60ba41308045001e006c2fa85f302ce04d400c926f01ee000c77a82d70ce204e403b4015802208dc005803905b20984022840f002610bc00080db001e003400d812f0bea17cc2f885e508a2252400a8229002e059c46c813511be00d493780f725d20c4c16b80250cc60d9a00ac00b002200e42dd8001231e003e006800b007204bc06d803300160b641308045081e03bc21891e50022006c11b85f50be62464009800f048e005416a82db0e320fdc09a801729220dbc04c8237123200440058039018201040f0401588a2002a006c0010019004e0058237025e145c004400d81b61f3c006800101b5004611b845c801b004c008812f164608dc005803908ba050400d85f50be604ac2dd8077001a10bc4a4906304fa001420890a7170e007c1b788fd07ee423c14f8644802701dc0058237025610bc4a4822900222f5c38d85f504fa0014208868d002e1dbca7091e7134e1d143a480652182433402d84fa8023004400982290e5a427a009c011046e1174005842b0071004638d8725002600445ac82fd167d004e09780ed01de26dc7f24011a82e002a007c00b085e006c11b812f0bea03c4231832108160edc00f93950536112a005c0010dc9002600480370071002600d81750f0e00e402e80292105000600a8009282e002400080870016005421883028017002404391ab008e002400794dd0dea002c913801500be00040998169010a2f741ad90310c8a08c4090400f808e0054004843100be021c000801100e2003c16782af033a026c343830329c60de40b486f517ba04cc042845d20ae3e2c05a8210801f004403880150012017c02380870002003c0b48013235604cc042802d0dea2f747c580b50dd5004e00a80090862021c0008302801f004400a800900be00040074011802a0024218805f010e0344066827b23c20abc09180231b524a54170400fa3c2048c30283c48013009c0008099001e002c0048011028601ba008c029046e00540058439003a081a004c029046e00542c7808b04da005c0008099001e002c0a18009245619940bd8479139600c414b4009801e00040a192d90132004c0048075007e38c414b400f802a002c00081d30ba2003c017809900920084185827b056a00f401480110252163c02183e307d200ec447862680230054017800101320124010830b04f60ad4008800b00d9010e11b81290b0620741f4804a807b002c09b4021805e1744a41800b0a32000404c802f001e005400580170052254c13a929500424b649ad88e10b1e1ecc8ef8043078e189a010c02f002e254c01083a700020264030800f001600f4115404ba4621802024c41d0671010e00a800107224acc07f403f8052005400083c70792253c25587d880770054000839128e603fa017c7ff067100ae0b493650eea2e443bc8bde802b009c005803f0052000404c800d005e00ec03c807d079200ac00a87810085005600a80010132002c01780791d0e04bc02880f50f1e043c1eb403b8016007400a812f00a200fc9e48029005e075400087df0b1a160c01d88111006044c134827914820da4063403f8052000404c800d005e0054005801d0186189c3ef858d00770f1c21b8496805f00540ce80010016021c219830329c6117415c86352686003c04d83910c06049403882af00c204141ad803b010a1bac05a852914fe066200ac02f010e005401f80490096483a024c02f007e009c00a80870092103c228804b885e04aa024c087002e000409591ab0266152201fc0150042002c000823707360c1c0308099074e3cac2b18083034d005601780870136009c00b800b000200b401f82d9029e05ac207845d1c86114421780150f0e03940768049136e3f543c78fd2807f00b40178087004e005c076800b000200fc08d806101320dfc2b180c9041a01cc04181b116061d5c78040498eee03b43e380e507263f5201fc00b065600a4013402d804e002c134802c805f009c00b8001005e050c19c87ff1aca1d4c03492c4805f00bc076802100160ce4134827906560c4422e8049094200fa017c00b05da327413c804b0dc2200c017873c8097327413c8021275a03b4005804b074e3f82025c0dd0ca5012684f8fd909fe429201fc0ed21a201ac7ec403d809a01b201dc10501be0bbca50401180d2004201cc01b068500be9718002804b4c2c90c4019808a133c19793ea801b00341c8802f00020094572840900310096017839108121f1c006802f0016000401280190092308a017c6e501b61f3c00d8ae5076a2cfa012c43b07661f4c0128ae4801b0034372800d0f3a1e5c1c8801b06860ed41d183ad007210bca48810d0f9e1f5c017819d12923522017c7cf00360d0c22e8c530f9e28346598c7901aa18dc0a0802f19ad00e65cb87cf1735) (q (ReplayFast.packedGroup 2 0x1e001800d003a2fcc0ce8b230016006c0308b9b027e0024002827d00e20bfc183811509ca2f7c0558007170e0d84582800f20f5001e005800d0036018400381d7216100360098bac801700040ed800d0016000406d87cf0006046c0f9801929c608844a4800317be006c5728b87021600745f9821d03ae) (ReplayFast.packedGroup 1 0xa800300020034005801d17e609f400284110d1a001c21782ff1292114459f80171e42097c3b7829f0021)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30621 : (runProg 6 (evenMask 217) (s30621,get4 s30621 0) p30621).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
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
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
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
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h8 h52 h60 h64 h72 h80 h84 h100 h103 h116 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30621 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,Z7130,(R u1 Z3 1)⟩,⟨Z750,(R Z4262 u84 84),Z750,Z750⟩,⟨(R u29 Z1506 29),(R Z4929 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2328 109),Z6102,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z157,Z3578,(R (R Z7377 u52 52) u116 116),Z157⟩,⟨(R u93 Z1082 93),(R (R Z4588 u100 100) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1763,Z5235,Z1763,Z1763⟩,⟨Z2522,Z6434,Z2522,Z2522⟩⟩,⟨⟨Z459,Z3858,(R (R Z7582 u52 52) u116 116),Z459⟩,⟨Z1219,(R (R Z4764 u8 8) u72 72),Z1219,Z1219⟩,⟨Z1993,(R Z5473 u103 103),Z1993,Z1993⟩,⟨Z2802,Z6745,Z2802,Z2802⟩⟩,⟨⟨Z567,Z4051,(R (R Z7803 u52 52) u116 116),Z567⟩,⟨Z1404,(R (R Z4833 u8 8) u72 72),Z1404,Z1404⟩,⟨Z2215,(R (R Z5764 u100 100) u103 103),Z2215,Z2215⟩,⟨Z3045,(R Z6902 u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3427,Z7179,(R u65 Z31 65)⟩,⟨(R Z798 u8 8),Z4362,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u29 Z1555 29),(R Z5004 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2361 109),Z6170,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3642,(R Z7427 u80 80),(R u65 Z221 65)⟩,⟨Z1127,(R Z4644 u103 103),Z1127,Z1127⟩,⟨Z1827,(R Z5322 u84 84),Z1827,Z1827⟩,⟨(R u49 Z2590 49),Z6534,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z497,Z3885,(R (R Z7654 u52 52) u116 116),Z497⟩,⟨(R u93 Z1281 93),(R (R Z4782 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z5561 u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z2844,(R Z6780 u80 80),Z2844,Z2844⟩⟩,⟨⟨Z583,Z4114,(R (R Z7840 u52 52) u116 116),Z583⟩,⟨(R u60 Z1422 60),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2238,(R (R Z5822 u103 103) u127 127),Z2238,Z2238⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z6943 u80 80),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3467,Z7255,(R u65 Z64 65)⟩,⟨(R Z930 u84 84),(R Z4474 u100 100),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u64 Z1625 64),Z5042,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u109 Z2412 109),(R (R Z6272 u52 52) u116 116),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z282,Z3688,(R (R (R Z7462 u52 52) u80 80) u116 116),Z282⟩,⟨Z1154,(R Z4731 u127 127),Z1154,Z1154⟩,⟨Z1936,(R (R Z5375 u84 84) u100 100),Z1936,Z1936⟩,⟨Z2734,(R (R Z6608 u52 52) u116 116),Z2734,Z2734⟩⟩,⟨⟨Z519,(R (R Z3995 u8 8) u72 72),Z7705,Z519⟩,⟨Z1343,(R (R Z4799 u8 8) u72 72),Z1343,Z1343⟩,⟨Z2151,Z5633,Z2151,Z2151⟩,⟨(R (R Z2892 u116 116) u128 128),Z6816,(R (R Z2892 u116 116) u128 128),(R (R Z2892 u116 116) u128 128)⟩⟩,⟨⟨Z607,(R Z4159 u103 103),Z607,Z607⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z4869 u8 8) u72 72),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2257,Z5968,Z2257,Z2257⟩,⟨Z3209,Z7019,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3536,(R Z7299 u80 80),(R u1 Z101 1)⟩,⟨Z988,Z4528,Z988,Z988⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5131,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2498 49),(R Z6340 u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3735,(R (R Z7506 u52 52) u116 116),(R Z323 u8 8)⟩,⟨Z1195,(R (R Z4747 u8 8) u72 72),Z1195,Z1195⟩,⟨Z1962,(R Z5423 u103 103),Z1962,Z1962⟩,⟨Z2776,Z6715,Z2776,Z2776⟩⟩,⟨⟨Z548,(R (R Z4027 u8 8) u72 72),Z7751,Z548⟩,⟨Z1381,(R (R (R Z4816 u8 8) u72 72) u100 100),Z1381,Z1381⟩,⟨Z2180,(R Z5713 u100 100),Z2180,Z2180⟩,⟨Z2979,(R (R Z6850 u52 52) u116 116),Z2979,Z2979⟩⟩,⟨⟨Z686,Z4206,Z686,Z686⟩,⟨(R u93 Z1488 93),(R (R Z4889 u8 8) u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2306 45),Z6036,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 (R u60 Z3281 60) 64),(R Z7074 u80 80),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,Z7148,(R u65 Z19 65)⟩,⟨(R Z774 u80 80),(R (R Z4310 u84 84) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1510 29),(R Z4941 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2333 45),Z6126,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z164 u8 8),Z3594,Z7395,(R Z164 u8 8)⟩,⟨Z1096,Z4599,Z1096,Z1096⟩,⟨Z1789,(R Z5260 u103 103),Z1789,Z1789⟩,⟨(R u49 Z2531 49),Z6460,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z472,Z3866,(R (R Z7606 u52 52) u116 116),Z472⟩,⟨Z1229,(R (R Z4769 u8 8) u72 72),Z1229,Z1229⟩,⟨Z2001,(R Z5524 u103 103),Z2001,Z2001⟩,⟨Z2807,Z6753,Z2807,Z2807⟩⟩,⟨⟨Z571,(R Z4060 u84 84),Z7808,Z571⟩,⟨Z1409,(R (R Z4838 u8 8) u72 72),Z1409,Z1409⟩,⟨Z2220,(R Z5772 u100 100),Z2220,Z2220⟩,⟨(R Z3049 u124 124),(R (R Z6911 u52 52) u116 116),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3439,(R Z7195 u80 80),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4388,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1567 29),(R Z5017 u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2365 109),(R (R Z6210 u52 52) u116 116),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3651,(R (R (R Z7438 u52 52) u80 80) u116 116),(R u65 Z233 65)⟩,⟨Z1133,Z4659,Z1133,Z1133⟩,⟨Z1836,(R Z5340 u84 84),Z1836,Z1836⟩,⟨(R u113 Z2614 113),Z6554,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z502,(R (R Z3976 u8 8) u72 72),(R (R Z7673 u52 52) u116 116),Z502⟩,⟨(R u93 Z1293 93),(R (R (R Z4786 u8 8) u72 72) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,(R Z5580 u127 127),Z2083,Z2083⟩,⟨(R u64 Z2854 64),(R Z6784 u80 80),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z588,(R Z4128 u84 84),Z588,Z588⟩,⟨Z1427,(R (R Z4855 u8 8) u72 72),Z1427,Z1427⟩,⟨Z2242,Z5838,Z2242,Z2242⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6960,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3489,(R (R Z7266 u52 52) u116 116),(R u65 Z68 65)⟩,⟨Z934,Z4491,Z934,Z934⟩,⟨Z1643,(R Z5073 u84 84),Z1643,Z1643⟩,⟨(R u64 Z2455 64),(R Z6304 u80 80),(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z293,Z3707,(R Z7471 u80 80),Z293⟩,⟨Z1167,(R (R (R Z4735 u8 8) u72 72) u84 84),Z1167,Z1167⟩,⟨Z1946,(R (R Z5380 u84 84) u100 100),Z1946,Z1946⟩,⟨Z2754,(R (R Z6656 u52 52) u116 116),Z2754,Z2754⟩⟩,⟨⟨Z531,(R (R Z4003 u8 8) u72 72),Z7715,Z531⟩,⟨Z1349,(R (R (R Z4803 u8 8) u72 72) u100 100),Z1349,Z1349⟩,⟨Z2159,(R Z5652 u127 127),Z2159,Z2159⟩,⟨(R u113 Z2928 113),Z6826,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z616 u80 80),Z4175,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z4874 u8 8) u72 72),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2269,Z5976,Z2269,Z2269⟩,⟨(R u64 Z3266 64),(R (R Z7024 u52 52) u116 116),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3545,(R (R Z7314 u52 52) u116 116),(R u65 Z115 65)⟩,⟨Z994,Z4547,Z994,Z994⟩,⟨Z1723,(R (R Z5156 u100 100) u127 127),Z1723,Z1723⟩,⟨(R u113 Z2508 113),Z6356,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3741,(R (R Z7533 u52 52) u116 116),(R (R Z348 u72 72) u103 103)⟩,⟨Z1199,(R (R (R Z4752 u8 8) u72 72) u84 84),Z1199,Z1199⟩,⟨Z1968,Z5441,Z1968,Z1968⟩,⟨Z2780,Z6721,Z2780,Z2780⟩⟩,⟨⟨Z555,(R (R Z4031 u8 8) u72 72),Z7769,Z555⟩,⟨Z1385,(R (R Z4820 u8 8) u72 72),Z1385,Z1385⟩,⟨Z2185,(R Z5725 u103 103),Z2185,Z2185⟩,⟨(R Z2993 u124 124),(R (R Z6863 u52 52) u116 116),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z696,(R Z4216 u100 100),Z696,Z696⟩,⟨(R u93 Z1492 93),(R (R Z4894 u8 8) u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2315 109),Z6050,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3317,Z7082,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3375,(R (R Z7159 u52 52) u116 116),(R u65 Z23 65)⟩,⟨Z781,Z4322,Z781,Z781⟩,⟨(R u93 Z1530 93),Z4957,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2337 45),Z6134,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3615,(R (R (R Z7405 u52 52) u80 80) u116 116),(R (R Z188 u72 72) u84 84)⟩,⟨Z1114,Z4616,Z1114,Z1114⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5290 u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2555 113),Z6478,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z482,Z3877,(R (R Z7618 u52 52) u116 116),Z482⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z4773 u8 8) u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2032,Z5535,Z2032,Z2032⟩,⟨(R Z2835 u127 127),Z6765,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z575,Z4074,(R (R Z7820 u52 52) u116 116),Z575⟩,⟨Z1413,(R (R Z4842 u8 8) u72 72),Z1413,Z1413⟩,⟨Z2225,(R Z5779 u100 100),Z2225,Z2225⟩,⟨(R u60 Z3055 60),(R Z6932 u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3455,Z7212,(R u1 Z40 1)⟩,⟨Z894,Z4408,Z894,Z894⟩,⟨(R u93 Z1581 93),(R Z5028 u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2386 45),Z6238,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z255,Z3671,(R (R (R Z7447 u52 52) u80 80) u116 116),Z255⟩,⟨Z1140,Z4679,Z1140,Z1140⟩,⟨(R u45 Z1873 45),(R Z5350 u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2626 u116 116),Z6574,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z507,(R (R Z3982 u8 8) u72 72),Z7685,Z507⟩,⟨Z1322,(R (R (R Z4790 u8 8) u72 72) u84 84),Z1322,Z1322⟩,⟨(R u109 Z2115 109),(R Z5607 u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2870,Z6795,Z2870,Z2870⟩⟩,⟨⟨Z593,Z4139,Z593,Z593⟩,⟨(R u60 Z1431 60),(R (R (R (R Z4860 u8 8) u72 72) u100 100) u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2246,Z5864,Z2246,Z2246⟩,⟨Z3158,(R (R Z6986 u52 52) u116 116),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z87,Z3500,(R (R Z7279 u52 52) u116 116),Z87⟩,⟨Z960,Z4499,Z960,Z960⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5084 u84 84),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2482 u128 128),(R Z6314 u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R Z297 u72 72),Z3715,(R (R (R Z7477 u52 52) u80 80) u116 116),(R Z297 u72 72)⟩,⟨Z1175,(R (R Z4739 u8 8) u72 72),Z1175,Z1175⟩,⟨Z1950,(R (R Z5391 u84 84) u103 103),Z1950,Z1950⟩,⟨Z2764,(R (R Z6664 u52 52) u116 116),Z2764,Z2764⟩⟩,⟨⟨Z537,(R (R Z4008 u8 8) u72 72),(R (R Z7720 u52 52) u116 116),Z537⟩,⟨Z1356,(R (R Z4807 u8 8) u72 72),Z1356,Z1356⟩,⟨Z2166,(R Z5662 u127 127),Z2166,Z2166⟩,⟨Z2946,Z6832,Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4188 u127 127),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1472 29),(R (R (R Z4878 u8 8) u72 72) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2291 u124 124),Z5986,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u64 (R u60 Z3270 60) 64),Z7064,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3564,Z7341,(R u65 Z125 65)⟩,⟨Z1001,(R Z4556 u100 100),Z1001,Z1001⟩,⟨Z1735,(R Z5197 u84 84),Z1735,Z1735⟩,⟨(R u113 Z2512 113),Z6402,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3763,(R (R Z7552 u52 52) u116 116),(R Z352 u103 103)⟩,⟨Z1203,(R (R Z4756 u8 8) u72 72),Z1203,Z1203⟩,⟨Z1973,Z5457,Z1973,Z1973⟩,⟨Z2784,Z6728,Z2784,Z2784⟩⟩,⟨⟨Z559,(R (R Z4035 u8 8) u72 72),(R (R Z7782 u52 52) u116 116),Z559⟩,⟨Z1391,(R (R (R Z4825 u8 8) u72 72) u127 127),Z1391,Z1391⟩,⟨Z2198,Z5745,Z2198,Z2198⟩,⟨(R Z2998 u124 124),(R (R Z6869 u52 52) u116 116),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4239,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1496 93),(R (R (R Z4900 u8 8) u72 72) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),Z6075,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3321,Z7100,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3384,Z7167,(R u65 Z27 65)⟩,⟨Z789,Z4336,Z789,Z789⟩,⟨(R u93 Z1534 93),Z4980,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2357 109),(R (R Z6148 u52 52) u116 116),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),Z3635,(R Z7419 u80 80),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨Z1121,(R Z4627 u103 103),Z1121,Z1121⟩,⟨Z1820,(R Z5312 u127 127),Z1820,Z1820⟩,⟨Z2575,Z6498,Z2575,Z2575⟩⟩,⟨⟨Z491,Z3881,Z7636,Z491⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z4777 u8 8) u72 72),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2042,(R Z5546 u100 100),Z2042,Z2042⟩,⟨(R (R Z2839 u103 103) u127 127),Z6772,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z579,Z4087,(R (R Z7833 u52 52) u116 116),Z579⟩,⟨Z1418,(R (R Z4847 u8 8) u72 72),Z1418,Z1418⟩,⟨Z2233,(R (R Z5785 u100 100) u127 127),Z2233,Z2233⟩,⟨(R u60 Z3062 60),(R Z6938 u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3462,Z7241,(R u1 Z44 1)⟩,⟨Z907,Z4447,Z907,Z907⟩,⟨(R u93 Z1593 93),(R Z5034 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2396 45),Z6258,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨(R Z269 u8 8),Z3677,(R (R (R Z7455 u52 52) u80 80) u116 116),(R Z269 u8 8)⟩,⟨Z1145,Z4715,Z1145,Z1145⟩,⟨(R Z1920 u103 103),(R (R Z5362 u84 84) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2714 113),Z6588,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z511,(R (R Z3990 u8 8) u72 72),Z7697,Z511⟩,⟨Z1329,(R (R (R Z4794 u8 8) u72 72) u84 84),Z1329,Z1329⟩,⟨(R u109 Z2128 109),(R Z5612 u100 100),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2888 u116 116) u128 128),Z6804,(R (R Z2888 u116 116) u128 128),(R (R Z2888 u116 116) u128 128)⟩⟩,⟨⟨Z600,(R Z4151 u100 100),Z600,Z600⟩,⟨Z1442,(R (R (R Z4864 u8 8) u72 72) u100 100),Z1442,Z1442⟩,⟨Z2251,Z5954,Z2251,Z2251⟩,⟨(R Z3205 u128 128),(R (R Z6995 u52 52) u116 116),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3506,(R Z7295 u80 80),(R u1 Z91 1)⟩,⟨(R Z983 u84 84),(R Z4515 u100 100),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5105 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R (R Z6326 u52 52) u80 80) u116 116),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z314,Z3721,(R (R Z7495 u52 52) u116 116),Z314⟩,⟨Z1180,(R (R (R Z4743 u8 8) u72 72) u103 103),Z1180,Z1180⟩,⟨Z1956,(R (R Z5407 u84 84) u127 127),Z1956,Z1956⟩,⟨Z2772,Z6701,Z2772,Z2772⟩⟩,⟨⟨Z544,(R (R Z4015 u8 8) u72 72),Z7738,Z544⟩,⟨Z1360,(R (R (R Z4812 u8 8) u72 72) u127 127),Z1360,Z1360⟩,⟨Z2176,(R (R Z5671 u100 100) u127 127),Z2176,Z2176⟩,⟨(R u60 Z2959 60),Z6841,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4196,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1484 93),(R (R Z4884 u8 8) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2298 45),(R (R Z6008 u52 52) u116 116),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z7070 u80 80),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3572,Z7355,(R u65 Z129 65)⟩,⟨(R u29 Z1050 29),(R Z4576 u100 100),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1759 u100 100),(R (R Z5207 u84 84) u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2516 113),Z6418,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3823,Z7571,(R u65 Z441 65)⟩,⟨Z1210,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1210,Z1210⟩,⟨Z1980,(R Z5466 u100 100),Z1980,Z1980⟩,⟨Z2795,Z6736,Z2795,Z2795⟩⟩,⟨⟨Z563,(R (R Z4044 u8 8) u72 72),Z7792,Z563⟩,⟨Z1396,(R (R Z4829 u8 8) u72 72),Z1396,Z1396⟩,⟨Z2211,(R Z5752 u127 127),Z2211,Z2211⟩,⟨(R u60 Z3006 60),(R (R Z6895 u52 52) u116 116),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z729,(R Z4254 u84 84),Z729,Z729⟩,⟨Z1500,(R Z4913 u103 103),Z1500,Z1500⟩,⟨(R u109 Z2323 109),Z6082,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3337,Z7114,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3353,(R (R Z7131 u52 52) u116 116),(R u1 Z5 1)⟩,⟨(R Z771 u80 80),(R Z4266 u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1507 29),(R Z4936 u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2329,(R Z6110 u80 80),Z2329,Z2329⟩⟩,⟨⟨Z161,Z3579,Z7381,Z161⟩,⟨(R u93 Z1083 93),(R Z4589 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1765,Z5254,Z1765,Z1765⟩,⟨(R u49 Z2528 49),Z6436,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z460,Z3860,Z7586,Z460⟩,⟨(R Z1224 u8 8),(R (R Z4766 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z1996,(R Z5480 u127 127),Z1996,Z1996⟩,⟨Z2803,Z6748,Z2803,Z2803⟩⟩,⟨⟨Z568,Z4052,(R (R Z7804 u52 52) u116 116),Z568⟩,⟨Z1406,(R (R Z4834 u8 8) u72 72),Z1406,Z1406⟩,⟨Z2217,(R (R Z5766 u100 100) u103 103),Z2217,Z2217⟩,⟨(R (R Z3046 u124 124) u127 127),Z6904,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3432,Z7181,(R u65 Z32 65)⟩,⟨(R Z803 u8 8),(R Z4368 u127 127),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u29 Z1564 29),Z5010,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2362 109),(R Z6174 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3644,(R (R (R Z7428 u52 52) u80 80) u116 116),(R u65 Z226 65)⟩,⟨Z1128,(R (R Z4647 u103 103) u127 127),Z1128,Z1128⟩,⟨Z1829,(R Z5328 u84 84),Z1829,Z1829⟩,⟨(R u49 Z2591 49),(R (R Z6546 u52 52) u116 116),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z498,Z3886,(R (R Z7661 u52 52) u116 116),Z498⟩,⟨(R u93 Z1286 93),(R (R (R Z4783 u8 8) u72 72) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5571 u127 127),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u64 Z2848 64),(R Z6781 u80 80),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z584,Z4115,Z7849,Z584⟩,⟨(R u60 Z1423 60),(R (R Z4852 u8 8) u72 72),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2239,(R Z5828 u103 103),Z2239,Z2239⟩,⟨(R u60 (R Z3076 u52 52) 60),Z6948,(R u60 (R Z3076 u52 52) 60),(R u60 (R Z3076 u52 52) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3472,Z7258,(R u65 Z65 65)⟩,⟨(R Z931 u84 84),(R Z4475 u100 100),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u64 Z1626 64),(R Z5056 u127 127),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u109 Z2421 109),Z6284,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z283,Z3689,(R Z7464 u80 80),Z283⟩,⟨Z1155,(R Z4732 u127 127),Z1155,Z1155⟩,⟨Z1937,(R (R Z5376 u84 84) u100 100),Z1937,Z1937⟩,⟨Z2748,(R (R Z6630 u52 52) u116 116),Z2748,Z2748⟩⟩,⟨⟨Z520,(R (R Z3996 u8 8) u72 72),(R (R Z7706 u52 52) u116 116),Z520⟩,⟨Z1344,(R (R Z4800 u8 8) u72 72),Z1344,Z1344⟩,⟨Z2156,Z5645,Z2156,Z2156⟩,⟨Z2916,Z6818,Z2916,Z2916⟩⟩,⟨⟨Z611,Z4163,Z611,Z611⟩,⟨(R Z1462 u124 124),(R (R Z4870 u8 8) u72 72),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 Z2258 60),(R Z5970 u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u64 Z3216 64),Z7020,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3540,(R Z7300 u80 80),(R u1 Z102 1)⟩,⟨Z990,Z4531,Z990,Z990⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5140 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2505 49),Z6350,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z340,Z3737,Z7509,Z340⟩,⟨Z1196,(R (R Z4749 u8 8) u72 72),Z1196,Z1196⟩,⟨Z1963,(R Z5433 u100 100),Z1963,Z1963⟩,⟨Z2777,(R Z6716 u80 80),Z2777,Z2777⟩⟩,⟨⟨Z550,(R (R Z4028 u8 8) u72 72),(R (R Z7754 u52 52) u116 116),Z550⟩,⟨Z1382,(R (R Z4817 u8 8) u72 72),Z1382,Z1382⟩,⟨Z2182,(R Z5715 u100 100),Z2182,Z2182⟩,⟨Z2989,Z6856,Z2989,Z2989⟩⟩,⟨⟨Z693,Z4207,Z693,Z693⟩,⟨(R u93 Z1489 93),(R (R Z4890 u8 8) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2312 45),(R Z6042 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 (R u60 Z3282 60) 64),(R (R (R Z7076 u52 52) u80 80) u116 116),(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3366,(R (R Z7152 u52 52) u116 116),(R u65 Z20 65)⟩,⟨Z776,Z4314,Z776,Z776⟩,⟨(R u93 Z1527 93),(R Z4945 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2334 45),Z6130,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z165,Z3596,(R Z7398 u80 80),Z165⟩,⟨Z1107,Z4607,Z1107,Z1107⟩,⟨Z1811,(R Z5267 u127 127),Z1811,Z1811⟩,⟨(R u49 Z2532 49),Z6462,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z475,Z3868,(R (R Z7612 u52 52) u116 116),Z475⟩,⟨Z1231,(R (R Z4770 u8 8) u72 72),Z1231,Z1231⟩,⟨Z2003,Z5526,Z2003,Z2003⟩,⟨Z2817,Z6757,Z2817,Z2817⟩⟩,⟨⟨Z572,Z4062,Z7815,Z572⟩,⟨Z1410,(R (R (R Z4839 u8 8) u72 72) u100 100),Z1410,Z1410⟩,⟨Z2222,(R (R Z5773 u100 100) u127 127),Z2222,Z2222⟩,⟨(R (R Z3050 u124 124) u127 127),Z6914,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3451,(R (R (R Z7196 u52 52) u80 80) u116 116),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4392 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1568 29),(R Z5019 u100 100),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2382,(R (R Z6212 u52 52) u116 116),Z2382,Z2382⟩⟩,⟨⟨(R u65 Z239 65),Z3653,(R Z7440 u80 80),(R u65 Z239 65)⟩,⟨Z1134,Z4667,Z1134,Z1134⟩,⟨(R Z1839 u52 52),(R Z5341 u84 84),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u113 Z2615 113),Z6562,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z503,(R (R Z3978 u8 8) u72 72),(R (R Z7674 u52 52) u116 116),Z503⟩,⟨Z1304,(R (R (R Z4787 u8 8) u72 72) u84 84),Z1304,Z1304⟩,⟨(R u45 Z2084 45),Z5587,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2856,(R Z6785 u80 80),Z2856,Z2856⟩⟩,⟨⟨Z589,Z4131,Z589,Z589⟩,⟨(R u60 Z1428 60),(R (R Z4857 u8 8) u72 72),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2243,Z5845,Z2243,Z2243⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6965 u52 52) u116 116),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3491,(R (R Z7272 u52 52) u116 116),(R u65 Z69 65)⟩,⟨Z936,Z4492,Z936,Z936⟩,⟨(R Z1653 u80 80),(R Z5074 u84 84),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2457,(R Z6309 u80 80),Z2457,Z2457⟩⟩,⟨⟨(R Z294 u72 72),Z3708,(R (R (R Z7474 u52 52) u80 80) u116 116),(R Z294 u72 72)⟩,⟨Z1169,(R (R Z4736 u8 8) u72 72),Z1169,Z1169⟩,⟨Z1947,(R (R (R Z5381 u84 84) u100 100) u127 127),Z1947,Z1947⟩,⟨Z2757,(R (R Z6658 u52 52) u116 116),Z2757,Z2757⟩⟩,⟨⟨Z533,(R (R Z4004 u8 8) u72 72),Z7716,Z533⟩,⟨Z1353,(R (R Z4804 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2160,(R Z5653 u100 100),Z2160,Z2160⟩,⟨(R u113 Z2933 113),Z6829,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z617 u80 80),Z4176,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1468 29),(R (R (R Z4875 u8 8) u72 72) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2272,Z5978,Z2272,Z2272⟩,⟨(R u64 Z3267 64),(R (R Z7025 u52 52) u116 116),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3546,Z7318,(R u65 Z116 65)⟩,⟨Z995,(R Z4552 u127 127),Z995,Z995⟩,⟨Z1729,(R Z5157 u103 103),Z1729,Z1729⟩,⟨(R u113 Z2509 113),Z6358,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3756,(R (R Z7540 u52 52) u116 116),(R (R Z349 u72 72) u103 103)⟩,⟨Z1200,(R (R Z4753 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1969,(R Z5442 u127 127),Z1969,Z1969⟩,⟨Z2781,Z6724,Z2781,Z2781⟩⟩,⟨⟨Z556,(R (R Z4032 u8 8) u72 72),(R (R Z7770 u52 52) u116 116),Z556⟩,⟨Z1386,(R (R Z4821 u8 8) u72 72),Z1386,Z1386⟩,⟨Z2187,Z5736,Z2187,Z2187⟩,⟨(R Z2994 u124 124),Z6865,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z714,Z4219,Z714,Z714⟩,⟨(R u93 Z1493 93),(R (R Z4896 u8 8) u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),Z6066,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3318,Z7083,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3376,(R (R Z7160 u52 52) u116 116),(R u65 Z24 65)⟩,⟨Z783,(R Z4331 u100 100),Z783,Z783⟩,⟨(R u93 Z1531 93),Z4970,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2338 45),Z6136,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3620,(R Z7411 u80 80),(R (R Z189 u72 72) u100 100)⟩,⟨Z1116,(R Z4619 u127 127),Z1116,Z1116⟩,⟨(R Z1815 u100 100),(R Z5302 u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2556 113),Z6480,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z485,Z3878,(R (R Z7621 u52 52) u116 116),Z485⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R (R Z4774 u8 8) u72 72) u100 100),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2033,Z5538,Z2033,Z2033⟩,⟨(R Z2836 u103 103),Z6767,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z576,Z4080,(R (R Z7821 u52 52) u116 116),Z576⟩,⟨Z1415,(R (R Z4843 u8 8) u72 72),Z1415,Z1415⟩,⟨Z2229,(R Z5781 u100 100),Z2229,Z2229⟩,⟨(R u60 Z3056 60),(R Z6935 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3456,(R (R Z7221 u52 52) u116 116),(R u1 Z41 1)⟩,⟨Z904,Z4415,Z904,Z904⟩,⟨(R u93 Z1582 93),(R Z5029 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2393 45),Z6242,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z256,Z3672,(R Z7449 u80 80),Z256⟩,⟨Z1142,Z4687,Z1142,Z1142⟩,⟨Z1894,(R (R Z5351 u84 84) u127 127),Z1894,Z1894⟩,⟨(R u49 Z2682 49),(R (R Z6578 u52 52) u116 116),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z508,(R (R Z3983 u8 8) u72 72),Z7688,Z508⟩,⟨Z1323,(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),Z1323,Z1323⟩,⟨(R u109 Z2116 109),(R Z5608 u100 100),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2876,Z6799,Z2876,Z2876⟩⟩,⟨⟨Z594,Z4142,Z594,Z594⟩,⟨(R u60 Z1432 60),(R (R (R Z4861 u8 8) u72 72) u100 100),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2248 60),(R Z5865 u127 127),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u64 Z3169 64),Z6990,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨Z88,Z3501,(R (R Z7280 u52 52) u116 116),Z88⟩,⟨Z962,Z4506,Z962,Z962⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5087 u84 84) u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2483 u80 80),(R Z6316 u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z298,Z3716,(R Z7484 u80 80),Z298⟩,⟨Z1177,(R (R Z4740 u8 8) u72 72),Z1177,Z1177⟩,⟨Z1951,(R (R (R Z5396 u84 84) u103 103) u127 127),Z1951,Z1951⟩,⟨Z2768,(R (R Z6666 u52 52) u116 116),Z2768,Z2768⟩⟩,⟨⟨Z539,(R (R (R Z4011 u8 8) u72 72) u100 100),(R (R Z7721 u52 52) u116 116),Z539⟩,⟨Z1357,(R (R Z4808 u8 8) u72 72),Z1357,Z1357⟩,⟨Z2170,(R Z5666 u100 100),Z2170,Z2170⟩,⟨(R u60 Z2947 60),(R (R Z6833 u52 52) u116 116),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4190 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1473 29),(R (R (R Z4879 u8 8) u72 72) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2292 u100 100) u124 124),Z5990,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R u64 (R u60 Z3271 60) 64),Z7065,(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3566,Z7344,(R u65 Z126 65)⟩,⟨Z1003,(R Z4563 u100 100),Z1003,Z1003⟩,⟨Z1736,(R (R Z5198 u84 84) u100 100),Z1736,Z1736⟩,⟨(R u113 Z2513 113),Z6404,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3765,(R (R Z7554 u52 52) u116 116),(R u1 Z408 1)⟩,⟨Z1205,(R (R Z4757 u8 8) u72 72),Z1205,Z1205⟩,⟨Z1974,Z5462,Z1974,Z1974⟩,⟨Z2785,Z6729,Z2785,Z2785⟩⟩,⟨⟨Z560,(R (R Z4036 u8 8) u72 72),(R (R Z7784 u52 52) u116 116),Z560⟩,⟨Z1392,(R (R Z4826 u8 8) u72 72),Z1392,Z1392⟩,⟨Z2199,(R Z5746 u127 127),Z2199,Z2199⟩,⟨Z2999,(R (R Z6870 u52 52) u116 116),Z2999,Z2999⟩⟩,⟨⟨(R Z721 u80 80),Z4247,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1497 93),(R (R (R Z4903 u8 8) u72 72) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),(R (R Z6078 u52 52) u116 116),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3325,(R (R Z7101 u52 52) u116 116),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3385,Z7170,(R u65 Z28 65)⟩,⟨Z790,(R Z4338 u103 103),Z790,Z790⟩,⟨(R u93 Z1535 93),(R Z4981 u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2358 109),Z6150,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),Z3637,(R Z7421 u80 80),(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨Z1122,(R Z4635 u103 103),Z1122,Z1122⟩,⟨Z1822,(R Z5313 u84 84),Z1822,Z1822⟩,⟨(R u49 Z2587 49),(R (R Z6510 u52 52) u116 116),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z492,Z3882,(R (R Z7637 u52 52) u116 116),Z492⟩,⟨Z1254,(R (R Z4778 u8 8) u72 72),Z1254,Z1254⟩,⟨(R Z2053 u8 8),(R Z5549 u100 100),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2840,(R (R Z6773 u52 52) u116 116),Z2840,Z2840⟩⟩,⟨⟨Z580,Z4088,(R (R Z7834 u52 52) u116 116),Z580⟩,⟨Z1419,(R (R (R Z4848 u8 8) u72 72) u127 127),Z1419,Z1419⟩,⟨Z2235,(R (R Z5788 u100 100) u127 127),Z2235,Z2235⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z6939 u80 80),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3463,(R (R Z7242 u52 52) u116 116),(R u1 Z45 1)⟩,⟨Z926,Z4455,Z926,Z926⟩,⟨Z1606,(R (R Z5035 u103 103) u127 127),Z1606,Z1606⟩,⟨(R u45 Z2397 45),Z6262,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3680,(R Z7456 u80 80),(R Z270 u8 8)⟩,⟨Z1146,(R Z4719 u127 127),Z1146,Z1146⟩,⟨Z1924,(R (R Z5363 u84 84) u100 100),Z1924,Z1924⟩,⟨(R u113 Z2719 113),Z6590,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z512,(R (R Z3991 u8 8) u72 72),Z7698,Z512⟩,⟨Z1330,(R (R (R Z4795 u8 8) u72 72) u84 84),Z1330,Z1330⟩,⟨Z2133,(R Z5613 u100 100),Z2133,Z2133⟩,⟨(R Z2889 u116 116),Z6811,(R Z2889 u116 116),(R Z2889 u116 116)⟩⟩,⟨⟨Z601,(R Z4152 u100 100),Z601,Z601⟩,⟨Z1445,(R (R (R Z4866 u8 8) u72 72) u100 100),Z1445,Z1445⟩,⟨(R u60 Z2252 60),Z5962,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R Z3206 u128 128),Z7002,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3530,(R Z7296 u80 80),(R u1 Z92 1)⟩,⟨(R Z984 u84 84),(R Z4516 u100 100),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5117 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R (R Z6328 u52 52) u80 80) u116 116),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z317,Z3722,Z7498,Z317⟩,⟨Z1181,(R (R Z4744 u8 8) u72 72),Z1181,Z1181⟩,⟨Z1957,(R (R Z5411 u84 84) u127 127),Z1957,Z1957⟩,⟨Z2773,Z6702,Z2773,Z2773⟩⟩,⟨⟨Z545,(R (R (R Z4019 u8 8) u72 72) u103 103),Z7739,Z545⟩,⟨Z1368,(R (R Z4813 u8 8) u72 72),Z1368,Z1368⟩,⟨Z2177,Z5693,Z2177,Z2177⟩,⟨(R u60 Z2962 60),(R (R Z6842 u52 52) u116 116),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z671,Z4198,Z671,Z671⟩,⟨(R u93 Z1485 93),(R (R Z4885 u8 8) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2299 45),Z6020,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 (R u60 Z3277 60) 64),(R Z7071 u80 80),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3574,(R (R Z7356 u52 52) u116 116),(R u65 Z130 65)⟩,⟨(R u93 Z1070 93),(R Z4583 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1760 u100 100),(R Z5212 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2518 113),(R (R Z6426 u52 52) u116 116),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3830,(R (R Z7572 u52 52) u116 116),(R u65 Z446 65)⟩,⟨Z1212,(R (R Z4761 u8 8) u72 72),Z1212,Z1212⟩,⟨Z1983,(R Z5467 u100 100),Z1983,Z1983⟩,⟨Z2796,Z6739,Z2796,Z2796⟩⟩,⟨⟨Z564,(R (R (R Z4046 u8 8) u72 72) u127 127),Z7794,Z564⟩,⟨Z1400,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1400,Z1400⟩,⟨Z2212,(R Z5754 u100 100),Z2212,Z2212⟩,⟨(R u60 Z3009 60),Z6897,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z732,(R Z4256 u84 84),Z732,Z732⟩,⟨(R u29 Z1501 29),(R Z4920 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2324 109),Z6086,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3339,Z7116,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3355,(R (R Z7139 u52 52) u116 116),(R u1 Z9 1)⟩,⟨(R Z772 u80 80),(R (R Z4276 u84 84) u100 100),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1508 29),(R Z4939 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2330 45),Z6118,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z162 u8 8),Z3591,(R (R Z7383 u52 52) u116 116),(R Z162 u8 8)⟩,⟨Z1091,(R Z4591 u103 103),Z1091,Z1091⟩,⟨Z1770,Z5256,Z1770,Z1770⟩,⟨(R u49 Z2529 49),Z6450,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z466,Z3861,(R (R Z7591 u52 52) u116 116),Z466⟩,⟨(R Z1226 u8 8),(R (R (R Z4767 u8 8) u72 72) u127 127),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z1998,(R Z5493 u127 127),Z1998,Z1998⟩,⟨Z2804,(R Z6749 u80 80),Z2804,Z2804⟩⟩,⟨⟨Z569,Z4056,(R (R Z7805 u52 52) u116 116),Z569⟩,⟨Z1407,(R (R Z4836 u8 8) u72 72),Z1407,Z1407⟩,⟨Z2218,(R (R (R Z5767 u100 100) u103 103) u127 127),Z2218,Z2218⟩,⟨(R (R Z3047 u124 124) u127 127),Z6906,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3433,(R Z7191 u80 80),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4374,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1565 29),(R Z5011 u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2363 109),Z6194,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3645,(R Z7430 u80 80),(R u65 Z227 65)⟩,⟨Z1131,(R (R Z4648 u103 103) u127 127),Z1131,Z1131⟩,⟨Z1831,(R (R Z5330 u84 84) u100 100),Z1831,Z1831⟩,⟨(R u113 Z2612 113),(R (R Z6548 u52 52) u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z499,Z3892,(R (R Z7667 u52 52) u116 116),Z499⟩,⟨(R u93 Z1287 93),(R (R (R Z4784 u8 8) u72 72) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R Z5576 u127 127),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R u64 Z2849 64),(R Z6782 u80 80),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z585,Z4123,Z585,Z585⟩,⟨Z1424,(R (R Z4853 u8 8) u72 72),Z1424,Z1424⟩,⟨Z2240,(R (R Z5831 u103 103) u127 127),Z2240,Z2240⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6953 u52 52) u116 116),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3475,(R (R Z7259 u52 52) u116 116),(R u65 Z66 65)⟩,⟨(R Z932 u84 84),Z4478,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1627,(R Z5065 u103 103),Z1627,Z1627⟩,⟨Z2435,Z6286,Z2435,Z2435⟩⟩,⟨⟨Z290,Z3690,(R Z7466 u80 80),Z290⟩,⟨Z1158,(R (R Z4733 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1943,(R (R Z5377 u84 84) u100 100),Z1943,Z1943⟩,⟨Z2749,(R (R Z6632 u52 52) u116 116),Z2749,Z2749⟩⟩,⟨⟨Z522,(R (R Z3998 u8 8) u72 72),Z7710,Z522⟩,⟨Z1347,(R (R Z4801 u8 8) u72 72),Z1347,Z1347⟩,⟨Z2157,Z5648,Z2157,Z2157⟩,⟨(R u113 Z2921 113),Z6822,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4167,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z4871 u8 8) u72 72),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u60 Z2261 60),(R Z5972 u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3237,(R (R Z7022 u52 52) u116 116),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3542,(R (R (R Z7301 u52 52) u80 80) u116 116),(R u1 Z103 1)⟩,⟨Z991,Z4532,Z991,Z991⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5148 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2506 113),Z6351,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z343,Z3738,(R (R Z7516 u52 52) u116 116),Z343⟩,⟨Z1197,(R (R (R Z4750 u8 8) u72 72) u127 127),Z1197,Z1197⟩,⟨Z1966,Z5434,Z1966,Z1966⟩,⟨Z2778,Z6717,Z2778,Z2778⟩⟩,⟨⟨Z551,(R (R Z4029 u8 8) u72 72),(R (R Z7756 u52 52) u116 116),Z551⟩,⟨Z1383,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1383,Z1383⟩,⟨Z2183,(R (R Z5716 u100 100) u127 127),Z2183,Z2183⟩,⟨Z2990,(R (R Z6857 u52 52) u116 116),Z2990,Z2990⟩⟩,⟨⟨Z694,Z4212,Z694,Z694⟩,⟨(R u93 Z1490 93),(R (R Z4892 u8 8) u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),(R Z6044 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R u60 Z3283 60) 64),(R Z7078 u80 80),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,Z7154,(R u65 Z21 65)⟩,⟨Z778,Z4316,Z778,Z778⟩,⟨(R u93 Z1528 93),(R Z4948 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2335 45),Z6131,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z166 u8 8),Z3613,(R Z7400 u80 80),(R Z166 u8 8)⟩,⟨Z1108,Z4608,Z1108,Z1108⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5275 u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2553 113),(R (R Z6470 u52 52) u116 116),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z477,Z3875,Z7614,Z477⟩,⟨Z1236,(R (R Z4771 u8 8) u72 72),Z1236,Z1236⟩,⟨Z2030,(R Z5531 u127 127),Z2030,Z2030⟩,⟨Z2820,(R (R Z6758 u52 52) u116 116),Z2820,Z2820⟩⟩,⟨⟨Z573,Z4066,(R (R Z7818 u52 52) u116 116),Z573⟩,⟨Z1411,(R (R Z4840 u8 8) u72 72),Z1411,Z1411⟩,⟨Z2223,(R Z5777 u100 100),Z2223,Z2223⟩,⟨(R Z3051 u127 127),Z6915,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3452,(R Z7199 u80 80),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4396,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1569 29),(R (R Z5020 u100 100) u127 127),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2383 45),Z6218,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z244,Z3656,(R Z7444 u80 80),Z244⟩,⟨Z1135,Z4668,Z1135,Z1135⟩,⟨(R Z1844 u52 52),(R (R Z5342 u84 84) u100 100),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2616 113),Z6569,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z504,(R (R Z3979 u8 8) u72 72),(R (R Z7676 u52 52) u116 116),Z504⟩,⟨Z1307,(R (R (R Z4788 u8 8) u72 72) u84 84),Z1307,Z1307⟩,⟨(R u45 Z2089 45),Z5601,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u64 Z2860 64),(R Z6786 u80 80),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z590,Z4132,Z590,Z590⟩,⟨(R u60 Z1429 60),(R (R (R Z4858 u8 8) u72 72) u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2244,(R Z5852 u127 127),Z2244,Z2244⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6976 u52 52) u116 116),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3495,Z7275,(R u65 Z70 65)⟩,⟨Z941,Z4494,Z941,Z941⟩,⟨(R Z1654 u128 128),(R Z5076 u84 84),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2466,(R Z6310 u80 80),Z2466,Z2466⟩⟩,⟨⟨(R Z295 u72 72),Z3710,(R (R (R Z7475 u52 52) u80 80) u116 116),(R Z295 u72 72)⟩,⟨Z1170,(R (R Z4737 u8 8) u72 72),Z1170,Z1170⟩,⟨Z1948,(R Z5388 u84 84),Z1948,Z1948⟩,⟨Z2762,(R (R Z6660 u52 52) u116 116),Z2762,Z2762⟩⟩,⟨⟨Z535,(R (R Z4006 u8 8) u72 72),(R (R Z7718 u52 52) u116 116),Z535⟩,⟨Z1354,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1354,Z1354⟩,⟨Z2162,(R Z5655 u103 103),Z2162,Z2162⟩,⟨(R u113 Z2934 113),Z6830,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4183,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1469 29),(R (R (R Z4876 u8 8) u72 72) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2275,Z5980,Z2275,Z2275⟩,⟨(R u64 Z3268 64),Z7060,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3547,(R (R Z7326 u52 52) u116 116),(R u65 Z117 65)⟩,⟨Z997,(R Z4553 u100 100),Z997,Z997⟩,⟨Z1730,(R Z5177 u127 127),Z1730,Z1730⟩,⟨(R u113 Z2510 113),(R (R Z6378 u52 52) u116 116),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3758,(R (R Z7546 u52 52) u116 116),(R (R Z350 u72 72) u103 103)⟩,⟨Z1201,(R (R Z4754 u8 8) u72 72),Z1201,Z1201⟩,⟨Z1971,(R Z5454 u100 100),Z1971,Z1971⟩,⟨Z2782,(R (R Z6725 u52 52) u116 116),Z2782,Z2782⟩⟩,⟨⟨Z557,(R (R Z4033 u8 8) u72 72),Z7774,Z557⟩,⟨Z1388,(R (R Z4822 u8 8) u72 72),Z1388,Z1388⟩,⟨Z2189,(R Z5737 u127 127),Z2189,Z2189⟩,⟨(R Z2995 u124 124),Z6866,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4220,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1494 93),(R (R (R Z4897 u8 8) u72 72) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),Z6070,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3319,(R (R Z7089 u52 52) u116 116),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3378,(R (R Z7161 u52 52) u116 116),(R u65 Z25 65)⟩,⟨Z784,(R Z4332 u100 100),Z784,Z784⟩,⟨(R u93 Z1532 93),(R Z4978 u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2339 45),Z6138,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3632,(R Z7412 u80 80),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1118,(R Z4620 u127 127),Z1118,Z1118⟩,⟨(R Z1817 u103 103),Z5308,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2557 113),Z6486,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z486,Z3879,Z7630,Z486⟩,⟨(R Z1251 u72 72),(R (R Z4775 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2036,(R Z5541 u127 127),Z2036,Z2036⟩,⟨(R (R Z2837 u103 103) u127 127),Z6768,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z577,(R Z4083 u100 100),Z7824,Z577⟩,⟨Z1416,(R (R Z4844 u8 8) u72 72),Z1416,Z1416⟩,⟨Z2230,(R (R Z5782 u100 100) u127 127),Z2230,Z2230⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z6936 u80 80),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3458,Z7238,(R u1 Z42 1)⟩,⟨Z905,Z4416,Z905,Z905⟩,⟨(R u93 Z1590 93),(R Z5030 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2394 45),Z6246,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z267,Z3674,(R Z7453 u80 80),Z267⟩,⟨Z1143,Z4688,Z1143,Z1143⟩,⟨(R u109 Z1905 109),(R (R Z5353 u84 84) u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),(R (R Z6580 u52 52) u116 116),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z509,(R (R Z3984 u8 8) u72 72),Z7689,Z509⟩,⟨Z1327,(R (R (R Z4792 u8 8) u72 72) u84 84),Z1327,Z1327⟩,⟨(R u109 Z2121 109),(R Z5610 u100 100),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2882,(R (R Z6800 u52 52) u116 116),Z2882,Z2882⟩⟩,⟨⟨Z595,Z4143,Z595,Z595⟩,⟨(R u60 Z1433 60),(R (R (R Z4862 u8 8) u72 72) u100 100),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2249,(R Z5868 u127 127),Z2249,Z2249⟩,⟨Z3183,Z6992,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3503,(R (R Z7281 u52 52) u116 116),(R u1 Z89 1)⟩,⟨Z979,(R Z4510 u127 127),Z979,Z979⟩,⟨(R (R Z1658 u80 80) u128 128),Z5089,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6318 u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R Z299 u72 72),Z3718,Z7489,(R Z299 u72 72)⟩,⟨Z1178,(R (R (R Z4741 u8 8) u72 72) u100 100),Z1178,Z1178⟩,⟨Z1953,(R Z5401 u84 84),Z1953,Z1953⟩,⟨Z2770,(R (R Z6668 u52 52) u116 116),Z2770,Z2770⟩⟩,⟨⟨Z542,(R (R (R Z4012 u8 8) u72 72) u100 100),Z7730,Z542⟩,⟨Z1358,(R (R Z4809 u8 8) u72 72),Z1358,Z1358⟩,⟨Z2171,(R Z5667 u100 100),Z2171,Z2171⟩,⟨(R u60 Z2949 60),Z6836,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4192 u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1477 29),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2294 u100 100) u124 124),Z6004,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨(R u64 Z3272 64),Z7066,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3568,Z7346,(R u65 Z127 65)⟩,⟨Z1006,(R Z4567 u100 100),Z1006,Z1006⟩,⟨Z1755,(R Z5204 u84 84),Z1755,Z1755⟩,⟨(R u113 Z2514 113),Z6406,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3773,(R (R Z7555 u52 52) u116 116),(R u65 Z434 65)⟩,⟨Z1206,(R (R (R Z4758 u8 8) u72 72) u100 100),Z1206,Z1206⟩,⟨Z1975,(R Z5463 u127 127),Z1975,Z1975⟩,⟨Z2786,Z6734,Z2786,Z2786⟩⟩,⟨⟨Z561,(R (R Z4042 u8 8) u72 72),(R (R Z7785 u52 52) u116 116),Z561⟩,⟨Z1394,(R (R Z4827 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2209,Z5748,Z2209,Z2209⟩,⟨(R u60 Z3003 60),(R (R Z6871 u52 52) u116 116),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z722,(R Z4251 u127 127),Z722,Z722⟩,⟨(R u93 Z1498 93),(R Z4905 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2321 109),(R (R Z6079 u52 52) u116 116),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3333,Z7111,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3417,(R Z7173 u80 80),(R u65 Z29 65)⟩,⟨Z793,(R Z4340 u103 103),Z793,Z793⟩,⟨(R u93 Z1536 93),(R Z4983 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2359 109),Z6154,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3639,(R Z7423 u80 80),(R u1 Z195 1)⟩,⟨Z1124,(R Z4636 u103 103),Z1124,Z1124⟩,⟨Z1823,(R Z5316 u84 84),Z1823,Z1823⟩,⟨(R u49 Z2588 49),(R (R Z6512 u52 52) u116 116),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z495,Z3883,Z7640,Z495⟩,⟨(R u29 Z1255 29),(R (R Z4779 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2070,(R (R Z5550 u100 100) u127 127),Z2070,Z2070⟩,⟨(R u64 Z2842 64),Z6777,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z581,Z4099,(R (R Z7835 u52 52) u116 116),Z581⟩,⟨(R u60 Z1420 60),(R (R (R Z4849 u8 8) u72 72) u100 100),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2236,(R Z5794 u103 103),Z2236,Z2236⟩,⟨(R u64 (R u60 Z3065 60) 64),(R (R (R Z6940 u52 52) u80 80) u116 116),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3464,Z7250,(R u65 Z62 65)⟩,⟨Z927,Z4462,Z927,Z927⟩,⟨Z1623,Z5036,Z1623,Z1623⟩,⟨(R u45 Z2398 45),Z6266,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z273 u8 8),Z3682,(R Z7457 u80 80),(R Z273 u8 8)⟩,⟨Z1147,(R Z4720 u127 127),Z1147,Z1147⟩,⟨Z1925,(R (R Z5372 u84 84) u127 127),Z1925,Z1925⟩,⟨(R u113 Z2726 113),Z6602,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z515,(R (R Z3992 u8 8) u72 72),(R (R Z7699 u52 52) u116 116),Z515⟩,⟨Z1333,(R (R (R Z4797 u8 8) u72 72) u84 84),Z1333,Z1333⟩,⟨Z2136,(R Z5615 u100 100),Z2136,Z2136⟩,⟨(R Z2890 u128 128),(R (R Z6812 u52 52) u116 116),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z605,Z4155,Z605,Z605⟩,⟨Z1451,(R (R (R (R Z4867 u8 8) u72 72) u100 100) u127 127),Z1451,Z1451⟩,⟨(R u60 Z2254 60),Z5964,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3207 u128 128),(R (R Z7003 u52 52) u116 116),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3531,(R Z7297 u80 80),(R u1 Z99 1)⟩,⟨(R Z985 u84 84),Z4520,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5119 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2490 49),(R Z6334 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z320,Z3724,Z7499,Z320⟩,⟨Z1184,(R (R Z4745 u8 8) u72 72),Z1184,Z1184⟩,⟨Z1960,(R (R Z5417 u84 84) u127 127),Z1960,Z1960⟩,⟨Z2774,Z6704,Z2774,Z2774⟩⟩,⟨⟨Z546,(R (R (R Z4020 u8 8) u72 72) u103 103),(R (R Z7742 u52 52) u116 116),Z546⟩,⟨Z1369,(R (R Z4814 u8 8) u72 72),Z1369,Z1369⟩,⟨Z2178,(R Z5701 u127 127),Z2178,Z2178⟩,⟨Z2965,Z6845,Z2965,Z2965⟩⟩,⟨⟨Z682,Z4202,Z682,Z682⟩,⟨(R u93 Z1486 93),(R (R Z4887 u8 8) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2302 45),Z6024,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 Z3278 64),(R Z7072 u80 80),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨Z139,Z3575,(R (R Z7364 u52 52) u116 116),Z139⟩,⟨(R u93 Z1076 93),(R Z4584 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1761 u100 100),Z5213,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2519 113),(R (R Z6428 u52 52) u116 116),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3840,Z7575,(R u65 Z447 65)⟩,⟨Z1214,(R (R Z4762 u8 8) u72 72),Z1214,Z1214⟩,⟨Z1984,(R Z5471 u100 100),Z1984,Z1984⟩,⟨Z2797,Z6741,Z2797,Z2797⟩⟩,⟨⟨Z565,(R (R (R Z4047 u8 8) u72 72) u127 127),(R (R Z7797 u52 52) u116 116),Z565⟩,⟨Z1402,(R (R Z4831 u8 8) u72 72),Z1402,Z1402⟩,⟨Z2213,(R Z5757 u100 100),Z2213,Z2213⟩,⟨Z3018,Z6899,Z3018,Z3018⟩⟩,⟨⟨Z747,(R Z4258 u84 84),Z747,Z747⟩,⟨(R u29 Z1502 29),(R Z4927 u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2325 109),Z6091,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3341,Z7124,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3357,(R (R Z7146 u52 52) u116 116),(R u1 Z18 1)⟩,⟨(R Z773 u80 80),(R Z4306 u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1509 29),(R Z4940 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2331 45),Z6122,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z163 u8 8),Z3593,(R (R Z7386 u52 52) u116 116),(R Z163 u8 8)⟩,⟨Z1095,Z4595,Z1095,Z1095⟩,⟨Z1788,(R Z5257 u127 127),Z1788,Z1788⟩,⟨(R u49 Z2530 49),Z6458,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z471,Z3864,(R (R Z7599 u52 52) u116 116),Z471⟩,⟨(R Z1227 u8 8),(R (R (R Z4768 u8 8) u72 72) u84 84),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z1999,(R Z5508 u127 127),Z1999,Z1999⟩,⟨Z2805,Z6752,Z2805,Z2805⟩⟩,⟨⟨Z570,(R Z4058 u84 84),(R (R Z7806 u52 52) u116 116),Z570⟩,⟨Z1408,(R (R (R Z4837 u8 8) u72 72) u127 127),Z1408,Z1408⟩,⟨Z2219,(R Z5770 u100 100),Z2219,Z2219⟩,⟨(R (R Z3048 u124 124) u127 127),Z6910,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z3434,(R Z7193 u80 80),Z35⟩,⟨(R u49 (R u1 Z846 1) 49),Z4387,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1566 29),(R Z5014 u100 100),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2364 109),Z6198,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3649,(R Z7437 u80 80),(R u65 Z232 65)⟩,⟨Z1132,Z4651,Z1132,Z1132⟩,⟨Z1833,(R (R Z5339 u84 84) u127 127),Z1833,Z1833⟩,⟨(R u113 Z2613 113),Z6550,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z501,(R (R Z3975 u8 8) u72 72),Z7669,Z501⟩,⟨(R u93 Z1292 93),(R (R (R Z4785 u8 8) u72 72) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2082 u72 72) u100 100),Z5577,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z2850,(R Z6783 u80 80),Z2850,Z2850⟩⟩,⟨⟨Z586,Z4124,Z586,Z586⟩,⟨(R u60 Z1426 60),(R (R Z4854 u8 8) u72 72),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2241,(R Z5833 u103 103),Z2241,Z2241⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6956,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3488,Z7263,(R u65 Z67 65)⟩,⟨(R Z933 u84 84),Z4486,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1637,Z5066,Z1637,Z1637⟩,⟨(R u64 Z2454 64),Z6287,(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨Z291,Z3691,(R (R (R Z7468 u52 52) u80 80) u116 116),Z291⟩,⟨Z1164,(R (R Z4734 u8 8) u72 72),Z1164,Z1164⟩,⟨Z1945,(R (R Z5378 u84 84) u100 100),Z1945,Z1945⟩,⟨Z2750,(R (R Z6654 u52 52) u116 116),Z2750,Z2750⟩⟩,⟨⟨Z529,(R (R Z4002 u8 8) u72 72),(R (R Z7712 u52 52) u116 116),Z529⟩,⟨Z1348,(R (R Z4802 u8 8) u72 72),Z1348,Z1348⟩,⟨Z2158,(R Z5649 u127 127),Z2158,Z2158⟩,⟨(R u113 Z2927 113),(R (R Z6823 u52 52) u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z614 u80 80),Z4168,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z4872 u8 8) u72 72),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u60 Z2262 60),Z5974,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u64 (R u60 Z3265 60) 64),(R (R Z7023 u52 52) u116 116),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3543,(R Z7305 u80 80),(R u1 Z104 1)⟩,⟨Z992,Z4540,Z992,Z992⟩,⟨Z1712,(R Z5150 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2507 113),Z6352,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3739,(R (R Z7525 u52 52) u116 116),(R Z347 u72 72)⟩,⟨Z1198,(R (R Z4751 u8 8) u72 72),Z1198,Z1198⟩,⟨Z1967,Z5438,Z1967,Z1967⟩,⟨Z2779,Z6720,Z2779,Z2779⟩⟩,⟨⟨Z554,(R (R Z4030 u8 8) u72 72),(R (R Z7757 u52 52) u116 116),Z554⟩,⟨Z1384,(R (R Z4819 u8 8) u72 72),Z1384,Z1384⟩,⟨Z2184,(R Z5717 u103 103),Z2184,Z2184⟩,⟨Z2991,Z6859,Z2991,Z2991⟩⟩,⟨⟨Z695,(R Z4215 u100 100),Z695,Z695⟩,⟨(R u93 Z1491 93),(R (R (R Z4893 u8 8) u72 72) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2314 109),Z6046,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3288 64),(R Z7080 u80 80),(R u64 Z3288 64),(R u64 Z3288 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3373,(R (R Z7158 u52 52) u116 116),(R u65 Z22 65)⟩,⟨Z780,Z4318,Z780,Z780⟩,⟨(R u93 Z1529 93),(R Z4956 u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2336 45),Z6132,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z167 u8 8),Z3614,(R Z7404 u80 80),(R Z167 u8 8)⟩,⟨Z1111,Z4615,Z1111,Z1111⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5276 u100 100) u127 127),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2554 113),(R (R Z6472 u52 52) u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z478,Z3876,Z7615,Z478⟩,⟨Z1242,(R (R Z4772 u8 8) u72 72),Z1242,Z1242⟩,⟨Z2031,Z5533,Z2031,Z2031⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6764 u80 80),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z574,Z4070,(R (R Z7819 u52 52) u116 116),Z574⟩,⟨Z1412,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1412,Z1412⟩,⟨Z2224,(R (R Z5778 u100 100) u127 127),Z2224,Z2224⟩,⟨(R u64 (R u60 Z3053 60) 64),(R (R Z6926 u52 52) u116 116),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3454,(R (R Z7209 u52 52) u116 116),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4399,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1580 93),(R Z5021 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2385 45),(R Z6234 u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z247,Z3665,(R Z7445 u80 80),Z247⟩,⟨Z1137,(R Z4672 u127 127),Z1137,Z1137⟩,⟨Z1871,(R Z5345 u84 84),Z1871,Z1871⟩,⟨(R u113 Z2617 113),Z6570,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z506,(R (R Z3980 u8 8) u72 72),Z7683,Z506⟩,⟨Z1321,(R (R (R (R Z4789 u8 8) u72 72) u84 84) u100 100),Z1321,Z1321⟩,⟨(R u109 Z2110 109),Z5606,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2869,(R (R (R Z6787 u52 52) u80 80) u116 116),Z2869,Z2869⟩⟩,⟨⟨Z591,Z4136,Z591,Z591⟩,⟨Z1430,(R (R (R Z4859 u8 8) u72 72) u100 100),Z1430,Z1430⟩,⟨(R u60 Z2245 60),(R Z5856 u127 127),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6979,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3498,(R (R Z7278 u52 52) u116 116),(R u65 Z71 65)⟩,⟨Z959,Z4498,Z959,Z959⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5081 u84 84),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2472,(R Z6312 u80 80),Z2472,Z2472⟩⟩,⟨⟨(R Z296 u72 72),Z3712,(R (R (R Z7476 u52 52) u80 80) u116 116),(R Z296 u72 72)⟩,⟨Z1172,(R (R Z4738 u8 8) u72 72),Z1172,Z1172⟩,⟨Z1949,(R (R Z5389 u84 84) u127 127),Z1949,Z1949⟩,⟨Z2763,(R (R Z6662 u52 52) u116 116),Z2763,Z2763⟩⟩,⟨⟨Z536,(R (R Z4007 u8 8) u72 72),(R (R Z7719 u52 52) u116 116),Z536⟩,⟨Z1355,(R (R Z4806 u8 8) u72 72),Z1355,Z1355⟩,⟨Z2164,Z5656,Z2164,Z2164⟩,⟨Z2942,Z6831,Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4184,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1470 29),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2281,Z5984,Z2281,Z2281⟩,⟨(R u64 (R u60 Z3269 60) 64),Z7061,(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3563,Z7330,(R u65 Z118 65)⟩,⟨Z1000,(R Z4555 u100 100),Z1000,Z1000⟩,⟨Z1734,(R Z5196 u84 84),Z1734,Z1734⟩,⟨(R u113 Z2511 113),Z6382,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3759,Z7549,(R (R Z351 u72 72) u103 103)⟩,⟨Z1202,(R (R Z4755 u8 8) u72 72),Z1202,Z1202⟩,⟨Z1972,Z5455,Z1972,Z1972⟩,⟨Z2783,Z6727,Z2783,Z2783⟩⟩,⟨⟨Z558,(R (R Z4034 u8 8) u72 72),(R (R Z7776 u52 52) u116 116),Z558⟩,⟨Z1389,(R (R Z4824 u8 8) u72 72),Z1389,Z1389⟩,⟨Z2197,(R Z5742 u127 127),Z2197,Z2197⟩,⟨(R Z2996 u124 124),Z6867,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4231,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1495 93),(R (R Z4899 u8 8) u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2318 109),Z6073,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3320,Z7095,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3382,Z7163,(R u65 Z26 65)⟩,⟨Z787,Z4334,Z787,Z787⟩,⟨(R u93 Z1533 93),Z4979,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2356 109),(R (R Z6146 u52 52) u116 116),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3633,(R (R (R Z7417 u52 52) u80 80) u116 116),(R (R Z191 u84 84) u100 100)⟩,⟨Z1119,(R Z4623 u103 103),Z1119,Z1119⟩,⟨Z1819,(R Z5309 u127 127),Z1819,Z1819⟩,⟨(R u113 Z2558 113),Z6494,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z488,Z3880,Z7635,Z488⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R (R Z4776 u8 8) u72 72) u103 103),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2041,(R Z5544 u100 100),Z2041,Z2041⟩,⟨(R (R Z2838 u103 103) u127 127),Z6771,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z578,(R Z4084 u100 100),Z7830,Z578⟩,⟨(R u60 Z1417 60),(R (R Z4845 u8 8) u72 72),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2232,(R Z5784 u100 100),Z2232,Z2232⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z6937 u80 80),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3460,Z7239,(R u1 Z43 1)⟩,⟨Z906,(R Z4431 u100 100),Z906,Z906⟩,⟨(R u93 Z1591 93),(R Z5032 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2395 45),Z6250,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z268 u8 8),Z3675,(R Z7454 u80 80),(R Z268 u8 8)⟩,⟨Z1144,(R Z4692 u127 127),Z1144,Z1144⟩,⟨(R u109 Z1906 109),(R Z5357 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2713 113),Z6582,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z510,(R (R (R Z3986 u8 8) u72 72) u84 84),(R (R Z7691 u52 52) u116 116),Z510⟩,⟨Z1328,(R (R (R Z4793 u8 8) u72 72) u84 84),Z1328,Z1328⟩,⟨(R u109 Z2122 109),(R Z5611 u100 100),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2887 u116 116) u128 128),Z6803,(R (R Z2887 u116 116) u128 128),(R (R Z2887 u116 116) u128 128)⟩⟩,⟨⟨Z599,Z4148,Z599,Z599⟩,⟨Z1440,(R (R (R Z4863 u8 8) u72 72) u100 100),Z1440,Z1440⟩,⟨(R u60 Z2250 60),(R Z5871 u127 127),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3202,Z6994,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3505,Z7290,(R u1 Z90 1)⟩,⟨Z980,(R Z4512 u127 127),Z980,Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5093,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6322 u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z300,Z3719,Z7494,Z300⟩,⟨Z1179,(R (R Z4742 u8 8) u72 72),Z1179,Z1179⟩,⟨Z1954,(R (R Z5402 u84 84) u127 127),Z1954,Z1954⟩,⟨Z2771,Z6676,Z2771,Z2771⟩⟩,⟨⟨Z543,(R (R Z4014 u8 8) u72 72),(R (R Z7735 u52 52) u116 116),Z543⟩,⟨Z1359,(R (R Z4811 u8 8) u72 72),Z1359,Z1359⟩,⟨Z2175,(R Z5670 u100 100),Z2175,Z2175⟩,⟨(R u60 Z2958 60),Z6837,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4194,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1483 29),(R (R (R (R Z4882 u8 8) u72 72) u103 103) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2297 45),(R (R Z6006 u52 52) u116 116),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R Z7069 u80 80),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3570,Z7351,(R u65 Z128 65)⟩,⟨(R u29 Z1044 29),(R Z4568 u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1756,(R Z5206 u84 84),Z1756,Z1756⟩,⟨(R u113 Z2515 113),Z6416,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3813,Z7568,(R u65 Z440 65)⟩,⟨Z1208,(R (R Z4759 u8 8) u72 72),Z1208,Z1208⟩,⟨Z1976,(R Z5464 u100 100),Z1976,Z1976⟩,⟨Z2787,Z6735,Z2787,Z2787⟩⟩,⟨⟨Z562,(R (R Z4043 u8 8) u72 72),Z7787,Z562⟩,⟨Z1395,(R (R (R Z4828 u8 8) u72 72) u100 100),Z1395,Z1395⟩,⟨Z2210,(R Z5749 u127 127),Z2210,Z2210⟩,⟨(R u60 Z3005 60),(R (R Z6872 u52 52) u116 116),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z724,(R Z4252 u127 127),Z724,Z724⟩,⟨(R u93 Z1499 93),(R Z4911 u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2322 109),(R (R Z6080 u52 52) u116 116),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3335,(R (R Z7112 u52 52) u116 116),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3422,Z7177,(R u65 Z30 65)⟩,⟨Z796,Z4347,Z796,Z796⟩,⟨Z1553,Z4991,Z1553,Z1553⟩,⟨(R u109 Z2360 109),Z6156,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z218,Z3641,(R Z7426 u80 80),Z218⟩,⟨Z1125,(R Z4643 u103 103),Z1125,Z1125⟩,⟨Z1825,(R (R Z5317 u84 84) u100 100),Z1825,Z1825⟩,⟨(R u49 Z2589 49),Z6533,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z496,Z3884,(R (R Z7646 u52 52) u116 116),Z496⟩,⟨(R u29 Z1267 29),(R (R Z4780 u8 8) u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z5560 u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z2843,(R Z6779 u80 80),Z2843,Z2843⟩⟩,⟨⟨Z582,Z4107,(R (R Z7838 u52 52) u116 116),Z582⟩,⟨Z1421,(R (R Z4850 u8 8) u72 72),Z1421,Z1421⟩,⟨Z2237,(R (R Z5795 u103 103) u127 127),Z2237,Z2237⟩,⟨(R u60 Z3068 60),(R Z6942 u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,(R (R Z7251 u52 52) u116 116),(R u65 Z63 65)⟩,⟨Z929,(R Z4466 u127 127),Z929,Z929⟩,⟨(R u64 Z1624 64),(R Z5041 u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2409 109),(R (R Z6270 u52 52) u116 116),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z281,Z3684,(R Z7459 u80 80),Z281⟩,⟨Z1148,(R Z4730 u127 127),Z1148,Z1148⟩,⟨Z1934,(R (R Z5373 u84 84) u100 100),Z1934,Z1934⟩,⟨Z2731,(R (R Z6606 u52 52) u116 116),Z2731,Z2731⟩⟩,⟨⟨Z518,(R (R Z3994 u8 8) u72 72),Z7703,Z518⟩,⟨Z1335,(R (R (R (R Z4798 u8 8) u72 72) u84 84) u127 127),Z1335,Z1335⟩,⟨Z2150,(R (R Z5616 u100 100) u127 127),Z2150,Z2150⟩,⟨(R (R Z2891 u116 116) u128 128),Z6815,(R (R Z2891 u116 116) u128 128),(R (R Z2891 u116 116) u128 128)⟩⟩,⟨⟨Z606,Z4156,Z606,Z606⟩,⟨(R Z1460 u84 84),(R (R (R Z4868 u8 8) u72 72) u103 103),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u60 Z2256 60),Z5966,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z3208 u128 128),(R (R Z7016 u52 52) u116 116),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3533,(R Z7298 u80 80),(R u1 Z100 1)⟩,⟨(R Z986 u84 84),(R Z4524 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5128 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2493 49),(R Z6338 u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3733,Z7505,(R Z321 u8 8)⟩,⟨Z1193,(R (R Z4746 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1961,Z5422,Z1961,Z1961⟩,⟨Z2775,Z6714,Z2775,Z2775⟩⟩,⟨⟨Z547,(R (R Z4023 u8 8) u72 72),(R (R Z7748 u52 52) u116 116),Z547⟩,⟨Z1380,(R (R Z4815 u8 8) u72 72),Z1380,Z1380⟩,⟨Z2179,(R Z5707 u127 127),Z2179,Z2179⟩,⟨Z2978,Z6849,Z2978,Z2978⟩⟩,⟨⟨Z684,Z4203,Z684,Z684⟩,⟨(R u93 Z1487 93),(R (R (R Z4888 u8 8) u72 72) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2303 45),Z6030,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 Z3280 64),(R Z7073 u80 80),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨Z141,Z3577,Z7373,Z141⟩,⟨(R u93 Z1077 93),(R (R Z4587 u100 100) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1762 u100 100),(R Z5227 u103 103),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2521 113),Z6430,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z455,Z3854,Z7576,Z455⟩,⟨Z1216,(R (R Z4763 u8 8) u72 72),Z1216,Z1216⟩,⟨Z1987,(R (R Z5472 u100 100) u127 127),Z1987,Z1987⟩,⟨Z2801,(R (R Z6742 u52 52) u116 116),Z2801,Z2801⟩⟩,⟨⟨Z566,(R (R (R Z4048 u8 8) u72 72) u127 127),Z7800,Z566⟩,⟨Z1403,(R (R Z4832 u8 8) u72 72),Z1403,Z1403⟩,⟨Z2214,(R Z5759 u100 100),Z2214,Z2214⟩,⟨Z3041,Z6901,Z3041,Z3041⟩⟩,⟨⟨Z748,(R Z4260 u84 84),Z748,Z748⟩,⟨(R u29 Z1505 29),Z4928,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2326 109),Z6095,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3351,Z7125,Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30621 ok30621)
