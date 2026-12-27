import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s40512 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 1153012772662280230) (lf 57349)) (node (lf 846763051944411276) (lf 105564659515436) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592303) (lf 1071946881670430756) (lf 4362592303) (lf 4362592303)) (node (lf 6778560549) (lf 9445705820233207054348) (lf 6778560549) (lf 6778560549))) (node (node (lf 684626317392527492) (lf 3219847) (lf 1099008059235991600) (lf 684626317392527492)) (node (lf 127555698196616) (lf 9298023804341949300790) (lf 127555698196616) (lf 127555698196616)) (node (lf 1495254456089477132) (lf 1130538759688732742) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 1135039063399415980) (lf 91269397528596) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1225005488064806924) (lf 86871619387416) (lf 8560262136579375169606) (lf 1225005488064806924)) (node (lf 11289920813158069854226) (lf 137997836484616) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 103367511432038939215151126) (lf 135249057988616) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134705544077493) (lf 7305739397988488773654) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 87421443301511) (lf 116558702215196) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953558553) (lf 1130494775867523092) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389402717) (lf 6124985642184786214924) (lf 8389402717) (lf 8389402717)) (node (lf 3244301) (lf 140749837434936) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3539279) (lf 1153035864957255718) (lf 4630618117)) (node (lf 8191210140077751713934) (lf 131952938975276) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806492703664705601592) (lf 138001863180336) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274535) (lf 108861181181966) (lf 7047274535) (lf 7047274535))) (node (node (lf 3020038157) (lf 6641530507245635469328) (lf 1062963873617641528) (lf 3020038157)) (node (lf 90673421238059478307651620) (lf 8855401031261475225664) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430150867) (lf 1130538760896692312) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946281) (lf 1153002877057630228) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161207443) (lf 100065759117336) (lf 9076897071433748742214) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 698136016963354636) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571222) (lf 1152996279987863560) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1024123) (lf 1098992668354969622) (lf 1024123) (lf 1024123))) (node (node (lf 7896026202252887867526) (lf 7084333437505344225310) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499755) (lf 137998776008726) (lf 499755) (lf 499755)) (node (lf 794719) (lf 127552744914956) (lf 794719) (lf 794719)) (node (lf 3440925) (lf 135253218738246) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1044942872669356080) (lf 1006706695)) (node (lf 1026919682631049348) (lf 105564793733166) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 15302434948) (lf 1130512370469748792) (lf 15302434948) (lf 15302434948)) (node (lf 9076870068535266164902) (lf 936849887092736014) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 774704907278172292) (lf 7822203192758487072784) (lf 9002902928456405270596) (lf 774704907278172292)) (node (lf 26941189316623) (lf 131955623329876) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726248130400632852) (lf 8559919828922833928200) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074449) (lf 1062963871201722388) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117108525670547) (lf 1245208) (lf 1108016364176457838) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 1130512367516958732) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509781) (lf 8560181037701221892104) (lf 123709622509781) (lf 123709622509781)) (node (lf 9335178535360133824700) (lf 134151425392676) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10330573028832560988168) (lf 105563719991326) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564827) (lf 16845930564) (lf 1564827) (lf 1564827)) (node (lf 1585337444088905816) (lf 8707610877302113878028) (lf 1585337444088905816) (lf 1585337444088905816)) (node (lf 3211559) (lf 130857453863016) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208417415) (lf 3244399) (lf 130855843250224) (lf 11208417415)) (node (lf 1035927981531652230) (lf 105565196386356) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7047159879) (lf 1130534361507938372) (lf 7047159879) (lf 7047159879)) (node (lf 8389533805) (lf 1071971070053826574) (lf 8389533805) (lf 8389533805))) (node (node (lf 96217938911371) (lf 116557896908816) (lf 8707908145663846449220) (lf 96217938911371)) (node (lf 35737416622125) (lf 138554572243056) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510330671253) (lf 675614714117668872) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662515) (lf 134150485868566) (lf 16443662515) (lf 16443662515))) (node (node (lf 7822230220957683957892) (lf 7896017197248293535772) (lf 9445795942803289505896) (lf 7822230220957683957892)) (node (lf 101717107859607) (lf 747682759824424974) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810635) (lf 9445705818034183798792) (lf 1810635) (lf 1810635)) (node (lf 3187075) (lf 1703984) (lf 3187075) (lf 3187075))) (node (node (lf 972878684850667656) (lf 95669054717996) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8389107765) (lf 17180917787) (lf 8389107765) (lf 8389107765)) (node (lf 1925349) (lf 7969876222341210996748) (lf 1925349) (lf 1925349)) (node (lf 3195187) (lf 8781532974780047196196) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 936856485773213734) (lf 1204357)) (node (lf 8117414155484147122316) (lf 116559775957036) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228243487) (lf 882796796832153638) (lf 4228243487) (lf 4228243487)) (node (lf 15638241445) (lf 666610813397794830) (lf 15638241445) (lf 15638241445))) (node (node (lf 9813857012692421804043) (lf 3441021) (lf 936856486981173304) (lf 9813857012692421804043)) (node (lf 15772000427) (lf 8265105215404137693238) (lf 15772000427) (lf 15772000427)) (node (lf 183625824583694) (lf 127557308735592) (lf 183625824583694) (lf 183625824583694)) (node (lf 7584211051) (lf 108861583835156) (lf 7584211051) (lf 7584211051))) (node (node (lf 114908697059465) (lf 9297933715856727310360) (lf 9076770970644182138950) (lf 114908697059465)) (node (lf 12282388627) (lf 891797947497889800) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881991) (lf 7305658325498614562824) (lf 122610110881991) (lf 122610110881991)) (node (lf 1103514964915290292) (lf 9445561710542689075222) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118207768879239) (lf 131951865233436) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416639157) (lf 891797948303196180) (lf 12416639157) (lf 12416639157)) (node (lf 6241820701) (lf 82472767504396) (lf 6241820701) (lf 6241820701)) (node (lf 3457297) (lf 127556503011396) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9463472261) (lf 3424597) (lf 9003074048749571244070) (lf 9463472261)) (node (lf 1315106069726666756) (lf 6715425586424339398702) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 141300197744825) (lf 118757658394672) (lf 141300197744825) (lf 141300197744825)) (node (lf 7986798631) (lf 129751902421006) (lf 7986798631) (lf 7986798631))) (node (node (lf 80999653353768227677749252) (lf 6346391609265000529936) (lf 1153035866165215288) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 123158187999296) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430134419) (lf 1130534364192292972) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913457) (lf 9002839851673342902292) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 15944596496403) (lf 105563317338136) (lf 1071975472529522776) (lf 15944596496403)) (node (lf 134702322573477) (lf 10403020812) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777753) (lf 9076626821371245559816) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 8781695096670051434518) (lf 2072701) (lf 2072701))) (node (node (lf 13745439023113) (lf 7084360459103108497438) (lf 13745439023113) (lf 13745439023113)) (node (lf 516123) (lf 1130512368188047382) (lf 516123) (lf 516123)) (node (lf 778271) (lf 6125057699778824273932) (lf 778271) (lf 778271)) (node (lf 3359007) (lf 15839395948) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1543626759) (lf 3473761) (lf 1107993268392067120) (lf 1543626759)) (node (lf 1324114368627269638) (lf 116559910174766) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 712775) (lf 1130534360702631992) (lf 712775) (lf 712775)) (node (lf 16175145189) (lf 936856484162600974) (lf 16175145189) (lf 16175145189))) (node (node (lf 25840603766799) (lf 95667175669776) (lf 1044949475913433156) (lf 25840603766799)) (node (lf 91276186993368266130636814) (lf 123159664394326) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119311307530437) (lf 7969633025762309292040) (lf 119311307530437) (lf 119311307530437)) (node (lf 141303419347153) (lf 9445777882225291624468) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 117108525703317) (lf 86871887822876) (lf 8707908156658962727000) (lf 117108525703317)) (node (lf 31339772698647) (lf 1130522263121756172) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159866687700) (lf 9445624753240890982408) (lf 123159866687700) (lf 123159866687700)) (node (lf 70926889394241) (lf 101166210285606) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 119307280507029) (lf 117658348077086) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056371) (lf 2056400) (lf 2056371) (lf 2056371)) (node (lf 123709890961617) (lf 882782497342357516) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326247) (lf 130857722298476) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122313) (lf 3457393) (lf 1044953867785797680) (lf 1122313)) (node (lf 12416508041) (lf 116560312827956) (lf 12416508041) (lf 12416508041)) (node (lf 5973254153) (lf 1153029267149291588) (lf 5973254153) (lf 5973254153)) (node (lf 8389500973) (lf 8781623034677966864398) (lf 8389500973) (lf 8389500973))) (node (node (lf 783705509597364358) (lf 131951059927056) (lf 9003074065242245660740) (lf 783705509597364358)) (node (lf 62126769446959) (lf 698136016694919176) (lf 62126769446959) (lf 62126769446959)) (node (lf 9003002018649834406036) (lf 9445408580458776805384) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9224480056519836713138) (lf 7305658333195195957270) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 17044108140551) (lf 100066027552796) (lf 9445831973799331790956) (lf 17044108140551)) (node (lf 135801968418967) (lf 891797947900542990) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827019) (lf 8781713103371979554824) (lf 1827019) (lf 1827019)) (node (lf 3260675) (lf 15972810800) (lf 3260675) (lf 3260675))) (node (node (lf 221195) (lf 7896017206044386557996) (lf 221195) (lf 221195)) (node (lf 12953559221) (lf 1130494776941264932) (lf 12953559221) (lf 12953559221)) (node (lf 1990891) (lf 7969885229540465754124) (lf 1990891) (lf 1990891)) (node (lf 3473717) (lf 8781541981979301953572) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 80273610948740) (lf 3440973) (lf 8781541983078813581350) (lf 80273610948740)) (node (lf 10551960982613777399830) (lf 117659287601196) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292335) (lf 138002669289510) (lf 12819292335) (lf 12819292335)) (node (lf 16443547845) (lf 936831195394785294) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476787339) (lf 3383707) (lf 936857586492817464) (lf 11476787339)) (node (lf 1053937981860438154) (lf 131953610063926) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15034097808) (lf 138004682899566) (lf 15034097808) (lf 15034097808)) (node (lf 132507192058031) (lf 130851816718356) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 114358941237388) (lf 7822203197156533583896) (lf 9076843028238220197958) (lf 114358941237388)) (node (lf 1482805) (lf 972862740790706184) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 891787497708060680) (lf 135804250415255) (lf 135804250415255)) (node (lf 13798700558169410289718) (lf 9076680872263355498518) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118209782145171) (lf 138548935098396) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639129) (lf 1044920335634071572) (lf 12416639129) (lf 12416639129)) (node (lf 15101305045) (lf 90169349013516) (lf 15101305045) (lf 15101305045)) (node (lf 3277077) (lf 135253084520516) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3473751) (lf 891813885987192880) (lf 10000375941)) (node (lf 11611185285) (lf 9297969756748374245422) (lf 11611185285) (lf 11611185285)) (node (lf 1153027620231151800) (lf 138004547862576) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257863) (lf 140747018862606) (lf 15638257863) (lf 15638257863))) (node (node (lf 86321394720901) (lf 6420241635954756255760) (lf 9445777902016500924472) (lf 86321394720901)) (node (lf 130303739076749) (lf 138551351017536) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972369477) (lf 1130538762775740532) (lf 48933972369477) (lf 48933972369477)) (node (lf 70926084186161) (lf 7969876226739257507860) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 46732801155093) (lf 8265105198911463276568) (lf 1062977069367787624) (lf 46732801155093)) (node (lf 101716973625493) (lf 1130493675819008012) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288983) (lf 7969876220142187741192) (lf 6510288983) (lf 6510288983)) (node (lf 114852565098911132447113276) (lf 91270471270436) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 48929945346057) (lf 8264961087021922041886) (lf 48929945346057) (lf 48929945346057)) (node (lf 94905178124558540946620442) (lf 11007123492) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123160269340830) (lf 936838891842076684) (lf 123160269340830) (lf 123160269340830)) (node (lf 3490079) (lf 17181573248) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4765048839) (lf 3162467) (lf 1044943972181000240) (lf 4765048839)) (node (lf 11745419399) (lf 123156980039726) (lf 11745419399) (lf 11745419399)) (node (lf 15436792007) (lf 1130512371275055172) (lf 15436792007) (lf 15436792007)) (node (lf 15906726091) (lf 936857583674245134) (lf 15906726091) (lf 15906726091))) (node (node (lf 25840603750407) (lf 100065222246416) (lf 1107999870696734788) (lf 25840603750407)) (node (lf 105015105872015) (lf 138552827412566) (lf 105015105872015) (lf 105015105872015)) (node (lf 117112149942421) (lf 666607514862911496) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153054011731837136) (lf 101165136543766) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 99516339626117) (lf 94568469331996) (lf 8781713147352444665944) (lf 99516339626117)) (node (lf 93694038668630720082395158) (lf 1130533258238197772) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123159866687640) (lf 1071971069651173384) (lf 123159866687640) (lf 123159866687640)) (node (lf 141304224555201) (lf 118758396592166) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 101715094446217) (lf 131951999451166) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227824150015983770) (lf 16846225512) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9445746397716005191888) (lf 1044912086343614476) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3506477) (lf 140753461313646) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9739988966106397196292) (lf 3277173) (lf 1108004263508508720) (lf 9739988966106397196292)) (node (lf 15637880997) (lf 131953475846196) (lf 15637880997) (lf 15637880997)) (node (lf 15772246155) (lf 1130522267014070342) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639725) (lf 9003074035555431710734) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1187857) (lf 1179664) (lf 9445831951809099235396) (lf 1187857)) (node (lf 62125695672337) (lf 10402988040) (lf 62125695672337) (lf 62125695672337)) (node (lf 1761367) (lf 107761266884616) (lf 1761367) (lf 1761367)) (node (lf 13724936101522781798484) (lf 882787994900496406) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 30238650327059) (lf 8855301932278463594524) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651925158) (lf 1044920335231418382) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056403) (lf 78074720927756) (lf 2056403) (lf 2056403)) (node (lf 3482023) (lf 107764488110136) (lf 3482023) (lf 3482023))) (node (node (lf 1269899) (lf 98967589650476) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 882795697320525860) (lf 12685058221) (lf 12685058221)) (node (lf 7852597349) (lf 9445624755439914237964) (lf 7852597349) (lf 7852597349)) (node (lf 3178809) (lf 9445777891021384646692) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 2483101701) (lf 3359055) (lf 1062963872409681958) (lf 2483101701)) (node (lf 855771350710796430) (lf 123156845821996) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1581121) (lf 1071947981182058534) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 91268994875406) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 83572547584016) (lf 9076689898154307928120) (lf 1155085)) (node (lf 59926672416805) (lf 8855392024062220468288) (lf 59926672416805) (lf 59926672416805)) (node (lf 131956429430928) (lf 1130531064315183192) (lf 131956429430928) (lf 131956429430928)) (node (lf 131957436268718) (lf 828743699055116308) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 10134659219) (lf 7084360455804573614104) (lf 9445795924111591833670) (lf 10134659219)) (node (lf 64325255864341) (lf 1071941932593037320) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804653068487) (lf 1062924286098276360) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805928259766) (lf 9002902903167637831702) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 118209782145159) (lf 8855211861385427648542) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953526425) (lf 10067337238) (lf 12953526425) (lf 12953526425)) (node (lf 14832803997) (lf 107761535320076) (lf 14832803997) (lf 14832803997)) (node (lf 3408153) (lf 127556637229126) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 1107986671322202160) (lf 13221666949)) (node (lf 15369281669) (lf 100067235512366) (lf 15369281669) (lf 15369281669)) (node (lf 1613893) (lf 140754333728816) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 882783596853985294) (lf 16040911015) (lf 16040911015))) (node (node (lf 6346382602072256233604) (lf 94567664025616) (lf 7969885260326791331908) (lf 6346382602072256233604)) (node (lf 1062952877763674252) (lf 117661971955796) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327403610133) (lf 7231754255613330292744) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192107241) (lf 8560181044298291658772) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 86321931657363) (lf 131951596797976) (lf 1153049061915361384) (lf 86321931657363)) (node (lf 6936804533563976614036) (lf 882790748511567884) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287332377) (lf 9002893888271801679880) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445872513900345131228) (lf 108862657576996) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 48932092846101) (lf 100066161770526) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548443) (lf 2056240) (lf 1548443) (lf 1548443)) (node (lf 1585320401457348696) (lf 9445471633052583362572) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227941) (lf 134154915053656) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355786375) (lf 3178857) (lf 1153030364848504880) (lf 13355786375)) (node (lf 15503515783) (lf 138550143057966) (lf 15503515783) (lf 15503515783)) (node (lf 126458200121478) (lf 1130522266879852612) (lf 126458200121478) (lf 126458200121478)) (node (lf 9224444023324234301610) (lf 9445624756539425865742) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96216999387275) (lf 105562780467216) (lf 8781623064364780814404) (lf 96216999387275)) (node (lf 1071952929991475342) (lf 1835104) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704738771141) (lf 8707529810309797806088) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986913395) (lf 118757322850326) (lf 7986913395) (lf 7986913395))) (node (node (lf 6641530511650192507012) (lf 95667980976156) (lf 9076870059731589120088) (lf 6641530511650192507012)) (node (lf 135802102669491) (lf 1107970729880502284) (lf 135802102669491) (lf 135802102669491)) (node (lf 778323) (lf 8560262102494514708488) (lf 778323) (lf 778323)) (node (lf 141304157438144) (lf 140748629475366) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 828746454143238280) (lf 6641611587432091074604) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575901) (lf 16846274670) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214564909264) (lf 7231952416195958210572) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3178801) (lf 972867685371478052) (lf 3178801) (lf 3178801)))) (node (node (node (lf 84122371432581) (lf 3277175) (lf 1099005860212703280) (lf 84122371432581)) (node (lf 127555698213028) (lf 1474612) (lf 127555698213028) (lf 127555698213028)) (node (lf 182526178721860) (lf 1071965573368102982) (lf 182526178721860) (lf 182526178721860)) (node (lf 139104127590573) (lf 675621311187435540) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 26939175837705) (lf 85772107743256) (lf 1071971073811923014) (lf 26939175837705)) (node (lf 11216124835161333678096) (lf 1130494775062216712) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 65426781003847) (lf 127552476479496) (lf 65426781003847) (lf 65426781003847)) (node (lf 134706483601589) (lf 1071939182068629526) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 84023517546404981246148614) (lf 7896161312436369653788) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653868811560468630) (lf 1152999578523361294) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956932425629850) (lf 7969633027961332547596) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211529) (lf 127555697705016) (lf 3211529) (lf 3211529))) (node (node (lf 10478164998020038606860) (lf 9297978762848117375020) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980091053) (lf 1130522264732368932) (lf 16980091053) (lf 16980091053)) (node (lf 7315693637) (lf 1107999866938638348) (lf 7315693637) (lf 7315693637)) (node (lf 3506491) (lf 828753594659766310) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3473729) (lf 936849888703348774) (lf 1161938600137375748)) (node (lf 990878240020267148) (lf 9298023798844391161900) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592287) (lf 1130537657895387172) (lf 4362592287) (lf 4362592287)) (node (lf 15906709733) (lf 8781695091172493295628) (lf 15906709733) (lf 15906709733))) (node (node (lf 1138699) (lf 3375485) (lf 1153051255569743920) (lf 1138699)) (node (lf 3154485291) (lf 105565330604086) (lf 3154485291) (lf 3154485291)) (node (lf 7449665551) (lf 1153059506604736582) (lf 7449665551) (lf 7449665551)) (node (lf 1135037413930598572) (lf 9932505108) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1225005488064806920) (lf 6420241640352802766872) (lf 8707836089169320017990) (lf 1225005488064806920)) (node (lf 12282405043) (lf 1130504670667014152) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748167) (lf 140746616209416) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041812513980628) (lf 936849887629606934) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 100615985504407) (lf 117658213859356) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953542169) (lf 137998641790996) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321693) (lf 666609713886167052) (lf 6510321693) (lf 6510321693)) (node (lf 3162383) (lf 108864805060676) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483200005) (lf 3162451) (lf 8707836071577133973542) (lf 2483200005)) (node (lf 1351717) (lf 138550008840236) (lf 1351717) (lf 1351717)) (node (lf 11806492703664705601584) (lf 108862053597232) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7986864231) (lf 13959806990) (lf 7986864231) (lf 7986864231))) (node (node (lf 1946263557) (lf 7822122127965194256400) (lf 1071971072872398904) (lf 1946263557)) (node (lf 90673421238059478307651596) (lf 117660629778496) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16309199059) (lf 1153059507812696152) (lf 16309199059) (lf 16309199059)) (node (lf 70926084202605) (lf 7969822183543728963604) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 14161436819) (lf 100065759117336) (lf 9445831952908610863174) (lf 14161436819)) (node (lf 93091568025198314593337364) (lf 698139315498287116) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076770979996205891734) (lf 7305739390291907379208) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072827) (lf 1153035863883513878) (lf 2072827) (lf 2072827))) (node (node (lf 7896026205551489900678) (lf 8855220868584682405918) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 499739) (lf 882790749182656534) (lf 499739) (lf 499739)) (node (lf 6510338079) (lf 129751768203276) (lf 6510338079) (lf 6510338079)) (node (lf 3473693) (lf 140750776959046) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1543577607) (lf 3375457) (lf 1062957271447273520) (lf 1543577607)) (node (lf 1368103) (lf 105564793733166) (lf 1368103) (lf 1368103)) (node (lf 125358554259588) (lf 114361558589496) (lf 125358554259588) (lf 125358554259588)) (node (lf 1908841) (lf 8707691943194918322190) (lf 1908841) (lf 1908841))) (node (node (lf 774704907479523460) (lf 8855220860888101011472) (lf 9076689904751377694788) (lf 774704907479523460)) (node (lf 61026184060967) (lf 138552693194836) (lf 61026184060967) (lf 61026184060967)) (node (lf 102762974708232082422267924) (lf 78074452492296) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303419363537) (lf 1098992668220751892) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 117110136283283) (lf 138548666662936) (lf 1153052360450244718) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 114359612309516) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441764505) (lf 8707754990291166740488) (lf 119311441764505) (lf 119311441764505)) (node (lf 2105473) (lf 135250937036836) (lf 2105473) (lf 2105473))) (node (node (lf 10330573028832560971784) (lf 116558836432926) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 2056383) (lf 13288824902) (lf 2056383) (lf 2056383)) (node (lf 123710025179345) (lf 9002758782482003574796) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227943) (lf 134155988795496) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355901063) (lf 3285391) (lf 134154378182704) (lf 13355901063)) (node (lf 12416508069) (lf 9298023803242437673012) (lf 12416508069) (lf 12416508069)) (node (lf 5973270537) (lf 1098986071620747332) (lf 5973270537) (lf 5973270537)) (node (lf 68727060930605) (lf 1153035863346642958) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96217938911367) (lf 117657408552976) (lf 8781695121958818873412) (lf 96217938911367)) (node (lf 26941189365777) (lf 2064508) (lf 26941189365777) (lf 26941189365777)) (node (lf 134704470204565) (lf 6789077433839769534472) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880275) (lf 135249997512726) (lf 16577880275) (lf 16577880275))) (node (node (lf 7822230220957885309060) (lf 98966515908636) (lf 9445804950002544263272) (lf 7822230220957885309060)) (node (lf 135802102669479) (lf 85221681004558) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056413) (lf 8707908112678497615880) (lf 2056413) (lf 2056413)) (node (lf 3195139) (lf 14496235568) (lf 3195139) (lf 3195139))) (node (node (lf 972878684850651272) (lf 95669054717996) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4094009373) (lf 17181139072) (lf 4094009373) (lf 4094009373)) (node (lf 1990885) (lf 8560172032700990390284) (lf 1990885) (lf 1990885)) (node (lf 3375413) (lf 7969885242734605287460) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138823) (lf 3408201) (lf 9002893904764476096550) (lf 1138823)) (node (lf 1302559) (lf 9298113870836938735660) (lf 1302559) (lf 1302559)) (node (lf 12953575607) (lf 1130511269750145062) (lf 12953575607) (lf 12953575607)) (node (lf 16443613413) (lf 82472901722126) (lf 16443613413) (lf 16443613413))) (node (node (lf 9597722763) (lf 3473789) (lf 8707746009480191049784) (lf 9597722763)) (node (lf 11745452171) (lf 117659958689846) (lf 11745452171) (lf 11745452171)) (node (lf 1504262754990080014) (lf 138004280246376) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 7584210991) (lf 13959856148) (lf 7584210991) (lf 7584210991))) (node (node (lf 114908697043081) (lf 94568200896536) (lf 9445705852119044259910) (lf 114908697043081)) (node (lf 16308953267) (lf 1130512367248523272) (lf 16308953267) (lf 16308953267)) (node (lf 122610110881943) (lf 936839991085285384) (lf 122610110881943) (lf 122610110881943)) (node (lf 1135041811574325428) (lf 7305793441184017317910) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 118209782161559) (lf 131951865233436) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107974297) (lf 1130512368053829652) (lf 101717107974297) (lf 101717107974297)) (node (lf 1024093) (lf 675616913140924428) (lf 1024093) (lf 1024093)) (node (lf 3490065) (lf 129755526299716) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000343173) (lf 3490133) (lf 9445795906519405789222) (lf 10000343173)) (node (lf 1315106070263537668) (lf 7084360467899201519662) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 141300197728441) (lf 138003205521456) (lf 141300197728441) (lf 141300197728441)) (node (lf 6912794663) (lf 130851414065166) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720907) (lf 7084261372214724771856) (lf 8707836081472738623544) (lf 86321394720907)) (node (lf 130303739125901) (lf 131954281152576) (lf 130303739125901) (lf 130303739125901)) (node (lf 16309182611) (lf 1130537662727225452) (lf 16309182611) (lf 16309182611)) (node (lf 70926084202545) (lf 9445561709443177447444) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 29139004465171) (lf 8855392002071987912728) (lf 1098997070293794904) (lf 29139004465171)) (node (lf 134702322573461) (lf 9396248588) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287348821) (lf 9445561702846107680776) (lf 53332287348821) (lf 53332287348821)) (node (lf 70926889558125) (lf 9076843001849941131286) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 31337759301653) (lf 98966650126366) (lf 31337759301653) (lf 31337759301653)) (node (lf 1007679) (lf 114359612391446) (lf 1007679) (lf 1007679)) (node (lf 15101321431) (lf 6789140486433576091660) (lf 15101321431) (lf 15101321431)) (node (lf 3408159) (lf 15973613678) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617368583) (lf 3490145) (lf 1153029265336860720) (lf 2617368583)) (node (lf 1324114369164140550) (lf 117659421818926) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 843847) (lf 1130537659237564472) (lf 843847) (lf 843847)) (node (lf 131957033582820) (lf 7969876223440722624526) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 2080514063) (lf 7822230214356251344912) (lf 1062963874422947908) (lf 2080514063)) (node (lf 91277957943850287122169870) (lf 131955757547606) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704738771155) (lf 8559928836122088685576) (lf 134704738771155) (lf 134704738771155)) (node (lf 141303419314385) (lf 90170020102166) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 99516071190661) (lf 6420241642551826022428) (lf 9003056061838852423768) (lf 99516071190661)) (node (lf 65424767508519) (lf 1044920335097200652) (lf 65424767508519) (lf 65424767508519)) (node (lf 1008925627905638552) (lf 972891877848842248) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 70926084087873) (lf 107763280150566) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 101715094462601) (lf 117658348077086) (lf 101715094462601) (lf 101715094462601)) (node (lf 1400987) (lf 14496784472) (lf 1400987) (lf 1400987)) (node (lf 141302345474265) (lf 891789696731316236) (lf 141302345474265) (lf 141302345474265)) (node (lf 3375405) (lf 135255768875116) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1677795335) (lf 3482023) (lf 1062968266563715120) (lf 1677795335)) (node (lf 15637880999) (lf 9298113875234985246772) (lf 15637880999) (lf 15637880999)) (node (lf 7046995977) (lf 114362498113606) (lf 7046995977) (lf 7046995977)) (node (lf 110016824881924623630630956) (lf 9076770939857856561166) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 783713206245908618) (lf 9298239956233342550032) (lf 9445795923012080205892) (lf 783713206245908618)) (node (lf 62125695688721) (lf 1130481580922486792) (lf 62125695688721) (lf 62125695688721)) (node (lf 9002984002601856041108) (lf 90169080578056) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007157) (lf 936839992024809494) (lf 2007157) (lf 2007157))) (node (node (lf 30238650343447) (lf 9297978754052024352796) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322647) (lf 114359612325902) (lf 135802505322647) (lf 135802505322647)) (node (lf 2056415) (lf 9003074032256896827400) (lf 2056415) (lf 2056415)) (node (lf 3293443) (lf 16375513136) (lf 3293443) (lf 3293443))) (node (node (lf 1286299) (lf 8855247897879028072492) (lf 1286299) (lf 1286299)) (node (lf 12953559213) (lf 137999715532836) (lf 12953559213) (lf 12953559213)) (node (lf 133056612319460) (lf 8560181039900245147660) (lf 133056612319460) (lf 133056612319460)) (node (lf 3506485) (lf 9445624768634053771300) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1089541) (lf 3457357) (lf 9445624769733565399078) (lf 1089541)) (node (lf 10551960982613777399822) (lf 9298122878036193493036) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 1130522264866586662) (lf 12819292319) (lf 12819292319)) (node (lf 16443547813) (lf 7969669057857863204878) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624270987) (lf 5756068777307456864272) (lf 7969885253729721565240) (lf 13624270987)) (node (lf 1417261) (lf 138550679928886) (lf 1417261) (lf 1417261)) (node (lf 16107839632) (lf 134154378502260) (lf 16107839632) (lf 16107839632)) (node (lf 131957436268774) (lf 134150351650836) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 114358941237384) (lf 95667712540696) (lf 9445777909713082318918) (lf 114358941237384)) (node (lf 29140480991253) (lf 1130522262853320712) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164807) (lf 114358336487432) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805995245751) (lf 936857584211116054) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 100615985488007) (lf 6420241643651337650206) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953526453) (lf 1130537656821645332) (lf 12953526453) (lf 12953526453)) (node (lf 16980386013) (lf 91268860657676) (lf 16980386013) (lf 16980386013)) (node (lf 3162391) (lf 140750642741316) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074117765) (lf 3178841) (lf 114361557778480) (lf 11074117765)) (node (lf 15369347237) (lf 98967723868206) (lf 15369347237) (lf 15369347237)) (node (lf 140750441922748) (lf 130852286480432) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638257831) (lf 936839991487938574) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743109) (lf 7084324422609508073488) (lf 9445795916415010439224) (lf 95117487743109)) (node (lf 846771849111306380) (lf 1572928) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327135158293) (lf 5460866824533992112136) (lf 64327135158293) (lf 64327135158293)) (node (lf 70926084153393) (lf 8560172037099036901396) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 46732801187861) (lf 117657945423896) (lf 1071984268622545000) (lf 46732801187861)) (node (lf 134702591025317) (lf 747682759690207244) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348761) (lf 8560172030501967134728) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304224719085) (lf 11006246948) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 48932092846103) (lf 8855256897381701435422) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564861) (lf 16845668388) (lf 1564861) (lf 1564861)) (node (lf 1843297) (lf 7969732107153134878732) (lf 1843297) (lf 1843297)) (node (lf 3522847) (lf 127557845188696) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597689991) (lf 3195235) (lf 1062958370958917680) (lf 9597689991)) (node (lf 15503581351) (lf 131953073193006) (lf 15503581351) (lf 15503581351)) (node (lf 14362927238) (lf 114362363895876) (lf 14362927238) (lf 14362927238)) (node (lf 15906726059) (lf 7969885230639977381902) (lf 15906726059) (lf 15906726059))) (node (node (lf 3154370575) (lf 9297978747454954586128) (lf 1153035866970521668) (lf 3154370575)) (node (lf 131403384938639) (lf 131956428636256) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470319253) (lf 6789068426640514777096) (lf 134704470319253) (lf 134704470319253)) (node (lf 1153054011731804368) (lf 107762206408726) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 117108525670533) (lf 9297933718055750565916) (lf 9003074076237361938520) (lf 117108525670533)) (node (lf 93696104730989123407855638) (lf 1071941932861472780) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159866671256) (lf 1098992667415445512) (lf 123159866671256) (lf 123159866671256)) (node (lf 141303419248833) (lf 129753513033766) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 119307280490633) (lf 138549069316126) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548349) (lf 15838961772) (lf 1548349) (lf 1548349)) (node (lf 1013431976714764496) (lf 1062926485121531916) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522861) (lf 135256305746036) (lf 3522861) (lf 3522861)))) (node (node (node (lf 84122371432583) (lf 3162487) (lf 1153040260453302320) (lf 84122371432583)) (node (lf 15637717129) (lf 9298239976024551850036) (lf 15637717129) (lf 15637717129)) (node (lf 15705137290) (lf 1044943975603830854) (lf 15705137290) (lf 15705137290)) (node (lf 139104396091621) (lf 9445795893325266255886) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9346855575561) (lf 138548129792016) (lf 972891882009591878) (lf 9346855575561)) (node (lf 62126769446929) (lf 16845438984) (lf 62126769446929) (lf 62126769446929)) (node (lf 65426915254343) (lf 108860778528776) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724904574675183108148) (lf 114359276011542) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 47830836371475) (lf 105563585773596) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651925142) (lf 1071941932995690510) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728667) (lf 6051171644292049518604) (lf 1728667) (lf 1728667)) (node (lf 3514795) (lf 108863999754296) (lf 3514795) (lf 3514795))) (node (node (lf 1286173) (lf 7084369473998944649260) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 1130511269615927332) (lf 12685058205) (lf 12685058205)) (node (lf 7047258181) (lf 972891878117277708) (lf 7047258181) (lf 7047258181)) (node (lf 3211577) (lf 9003074047650059616292) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 4630585349) (lf 3408207) (lf 1071971071664439334) (lf 4630585349)) (node (lf 999886538786652302) (lf 9298167914032467279916) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 70922862534705) (lf 1130537658029604902) (lf 70922862534705) (lf 70922862534705)) (node (lf 7449944167) (lf 9529851918) (lf 7449944167) (lf 7449944167))) (node (node (lf 1946263563) (lf 83572547584016) (lf 9445624779629170049080) (lf 1946263563)) (node (lf 59926672416781) (lf 116561118134336) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728595) (lf 1130533263338471512) (lf 1728595) (lf 1728595)) (node (lf 131957436235950) (lf 882786895388868628) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 12013707411) (lf 98966247473176) (lf 9003083073541012045894) (lf 12013707411)) (node (lf 33538661720085) (lf 1130534357481406472) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804116066455) (lf 1071931485487235080) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805928128694) (lf 972891878788366358) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 6715326495144419672198) (lf 94568603549726) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 864792845495992472) (lf 16845553686) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16980353181) (lf 108861046964236) (lf 16980353181) (lf 16980353181)) (node (lf 3424537) (lf 129755660517446) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 891820483057057840) (lf 13221798021)) (node (lf 99517413499013) (lf 100067235512366) (lf 99517413499013) (lf 99517413499013)) (node (lf 696389) (lf 882806692436803640) (lf 696389) (lf 696389)) (node (lf 16577781959) (lf 114358739140622) (lf 16577781959) (lf 16577781959))) (node (node (lf 702640716170477700) (lf 9297933711458680799248) (lf 8560181070686570725444) (lf 702640716170477700)) (node (lf 8707709974640019669132) (lf 123159530176596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327135043605) (lf 7305541231908302716936) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363565) (lf 9445624759837960749076) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 99516071190675) (lf 9298239960631389061144) (lf 1071986467645800556) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 882782501033508876) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973385241) (lf 9445615746041636225032) (lf 5973385241) (lf 5973385241)) (node (lf 9445872513900345131196) (lf 13959987236) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 48932092846089) (lf 8855301933377975222302) (lf 48932092846089) (lf 48932092846089)) (node (lf 2056381) (lf 12349300792) (lf 2056381) (lf 2056381)) (node (lf 12987084341976450695256) (lf 7231871351402665394188) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3260709) (lf 135254426697816) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134610055) (lf 3211625) (lf 118761215164464) (lf 10134610055)) (node (lf 100617059360903) (lf 100067638165556) (lf 100617059360903) (lf 100617059360903)) (node (lf 5973270597) (lf 1044942876092203076) (lf 5973270597) (lf 5973270597)) (node (lf 1941613) (lf 972891878251495438) (lf 1941613) (lf 1941613))) (node (node (lf 87420906365063) (lf 105562780467216) (lf 9002983993249698086980) (lf 87420906365063)) (node (lf 1071961176664260750) (lf 138553498501216) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311307415701) (lf 9445399573259522048008) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852679251) (lf 127553416003606) (lf 7852679251) (lf 7852679251))) (node (node (lf 7822122132367603810436) (lf 9297942725255005323292) (lf 9445804941206451241048) (lf 7822122132367603810436)) (node (lf 105015777091751) (lf 10403037198) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765696389844770111514) (lf 8707836055084459556872) (lf 12765696389844770111514) (lf 12765696389844770111514)) (node (lf 1157563658807279808) (lf 12348489776) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 972861642219094152) (lf 7084333445201925619756) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8389140541) (lf 16846323828) (lf 8389140541) (lf 8389140541)) (node (lf 1153045214430691536) (lf 8707691942095406694412) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3211569) (lf 1098968476816900132) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9731907717) (lf 3342711) (lf 1108013059601662000) (lf 9731907717)) (node (lf 127554490237064) (lf 138550545711156) (lf 127554490237064) (lf 127554490237064)) (node (lf 182525104783372) (lf 1071965571220619334) (lf 182525104783372) (lf 182525104783372)) (node (lf 1135039063399416036) (lf 6789077440436839301140) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10035244958226898321416) (lf 9297861658262689251352) (lf 1098992671576195142) (lf 10035244958226898321416)) (node (lf 1466419) (lf 74770012135432) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 129751499767816) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664461525) (lf 1098960780235505686) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 87421443301523) (lf 8855392004271011168284) (lf 87421443301523) (lf 87421443301523)) (node (lf 1515577) (lf 10403086356) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 8707502790911056789516) (lf 1810525) (lf 1810525)) (node (lf 3260681) (lf 129754720993336) (lf 3260681) (lf 3260681))) (node (node (lf 85837127663780156267462668) (lf 100067101294636) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091037) (lf 1044925283906158628) (lf 16980091037) (lf 16980091037)) (node (lf 7315693605) (lf 8560262104693537964044) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 882796790993518630) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 1106053) (lf 3506497) (lf 8707691956389057855526) (lf 1106053)) (node (lf 990895282651873428) (lf 105564659515436) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228309039) (lf 137999849750566) (lf 4228309039) (lf 4228309039)) (node (lf 16443580645) (lf 9003074034455920082956) (lf 16443580645) (lf 16443580645))) (node (node (lf 1006739467) (lf 3391869) (lf 1153052355081388080) (lf 1006739467)) (node (lf 11745468587) (lf 116560447045686) (lf 11745468587) (lf 11745468587)) (node (lf 183625824583750) (lf 118761215713368) (lf 183625824583750) (lf 183625824583750)) (node (lf 1135039063399366828) (lf 101165002326036) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 79724190736521) (lf 8855211858086892765208) (lf 8781623065464292442182) (lf 79724190736521)) (node (lf 12148170899) (lf 882790748243132424) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415315) (lf 8707601867903835865096) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135041812513980596) (lf 7969822184643240591382) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118208171548823) (lf 9298122869240100470812) (lf 118208171548823) (lf 118208171548823)) (node (lf 1405154423445291032) (lf 1130504671472320532) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 761941) (lf 7231790286609372577804) (lf 761941) (lf 761941)) (node (lf 3375377) (lf 13960249412) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630683653) (lf 3375445) (lf 9076770953051996094502) (lf 4630683653)) (node (lf 1315079681447600132) (lf 1409068) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 11806492703664705568816) (lf 138001997414448) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7449927751) (lf 118756785979406) (lf 7449927751) (lf 7449927751))) (node (node (lf 3020005381) (lf 85771570872336) (lf 1098992670636671032) (lf 3020005381)) (node (lf 90673421238057828838834188) (lf 9298122889031309770816) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14295916691) (lf 1130533264412213352) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946225) (lf 8560117993903508357140) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7748434236364146507923) (lf 7822284261949826400280) (lf 1044953874765250648) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 1130484879725854732) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061472918) (lf 936849886690082824) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056435) (lf 8560262110191096102934) (lf 2056435) (lf 2056435))) (node (node (lf 7896026205551422750854) (lf 95668115193886) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516147) (lf 1130511268676403222) (lf 516147) (lf 516147)) (node (lf 778327) (lf 135249326424076) (lf 778327) (lf 778327)) (node (lf 3490077) (lf 14497218648) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 1071964470836232240) (lf 2617319431)) (node (lf 1324087980348203014) (lf 8855392014166615818286) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 125358554259588) (lf 1130522266074546232) (lf 125358554259588) (lf 125358554259588)) (node (lf 1621357445551800420) (lf 9445561706144642564110) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1171471) (lf 95667175669776) (lf 9445624786226239815748) (lf 1171471)) (node (lf 61026184060943) (lf 1736788) (lf 61026184060943) (lf 61026184060943)) (node (lf 102762974726246480931749908) (lf 639585917098639368) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419347177) (lf 1153035863749296148) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 86321931657349) (lf 6346391615862070296604) (lf 1153055658985128052) (lf 86321931657349)) (node (lf 1499191) (lf 138002669076492) (lf 1499191) (lf 1499191)) (node (lf 123709622509721) (lf 8781541966586139164680) (lf 123709622509721) (lf 123709622509721)) (node (lf 70926889525345) (lf 140748495257636) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 84122774184073) (lf 116558836432926) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466539) (lf 16845946950) (lf 1466539) (lf 1466539)) (node (lf 141302345490649) (lf 9445480640251838119948) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260711) (lf 135255500439656) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13356032135) (lf 3375473) (lf 135253889826864) (lf 13356032135)) (node (lf 11208532105) (lf 105565196386356) (lf 11208532105) (lf 11208532105)) (node (lf 7047012361) (lf 1130537660042870852) (lf 7047012361) (lf 7047012361)) (node (lf 7584194605) (lf 8560262105793049591822) (lf 7584194605) (lf 7584194605))) (node (node (lf 6420178585566483398790) (lf 123154966773776) (lf 9445777908613570691140) (lf 6420178585566483398790)) (node (lf 62125695688749) (lf 698134917183275016) (lf 62125695688749) (lf 62125695688749)) (node (lf 9003002018649834406084) (lf 7305586267904576503816) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880243) (lf 140747555733526) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 98966515908636) (lf 9445831971600308535400) (lf 1237015)) (node (lf 135802102669463) (lf 882790748645785614) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810587) (lf 8781695088973470040072) (lf 1810587) (lf 1810587)) (node (lf 3219847) (lf 15570108464) (lf 3219847) (lf 3219847))) (node (node (lf 237595) (lf 7084360466799689891884) (lf 237595) (lf 237595)) (node (lf 8389107757) (lf 17180917883) (lf 8389107757) (lf 8389107757)) (node (lf 1925351) (lf 8707745985290935238668) (lf 1925351) (lf 1925351)) (node (lf 3391797) (lf 8560181053094384680996) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204359) (lf 3375437) (lf 936857585284857894) (lf 1204359)) (node (lf 10551816850382935736334) (lf 116559775957036) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575599) (lf 891803996086911014) (lf 12953575599) (lf 12953575599)) (node (lf 15906676933) (lf 675618012652552206) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476770955) (lf 3506557) (lf 9002893914660080746552) (lf 11476770955)) (node (lf 15772016811) (lf 117659958689846) (lf 15772016811) (lf 15772016811)) (node (lf 132506252353681) (lf 138004548681836) (lf 132506252353681) (lf 132506252353681)) (node (lf 13503521126143666995246) (lf 118757188632596) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 79724123619464) (lf 6641611576436974796824) (lf 8707908146763358076998) (lf 79724123619464)) (node (lf 16308920467) (lf 114359612276744) (lf 16308920467) (lf 16308920467)) (node (lf 135804250415303) (lf 8781397851398063046664) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 936856484699471894) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488019) (lf 138548935098396) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526455) (lf 114359612375060) (lf 12953526455) (lf 12953526455)) (node (lf 761885) (lf 7231799293808627335180) (lf 761885) (lf 761885)) (node (lf 3522833) (lf 130855037943876) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074084997) (lf 3539285) (lf 9445804913718660546598) (lf 11074084997)) (node (lf 10773348927599370608644) (lf 7822230230848925761582) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 106115624304824) (lf 127553751547952) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040927463) (lf 134149948997646) (lf 16040927463) (lf 16040927463))) (node (node (lf 95117487743115) (lf 86871082516496) (lf 9076770962947600744504) (lf 95117487743115)) (node (lf 103915460010125) (lf 9298239982621621616704) (lf 103915460010125) (lf 103915460010125)) (node (lf 1089988771796639890) (lf 1130537662861443182) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 70926084186217) (lf 7305793440084505690132) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 29139004497941) (lf 116558433779736) (lf 1108004269548552280) (lf 29139004497941)) (node (lf 103916265447589) (lf 16845471756) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973401685) (lf 7305793433487435923464) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658288700) (lf 9445804904922567524374) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 48929945346069) (lf 9297969747952281223198) (lf 48929945346069) (lf 48929945346069)) (node (lf 352283) (lf 1044920335768289302) (lf 352283) (lf 352283)) (node (lf 15101321375) (lf 7231862344203410636812) (lf 15101321375) (lf 15101321375)) (node (lf 3440927) (lf 16376266868) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617434119) (lf 3514795) (lf 114362497417264) (lf 2617434119)) (node (lf 10847144912193109417990) (lf 117659421818926) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5839052807) (lf 1153059505665212472) (lf 5839052807) (lf 5839052807)) (node (lf 7449976939) (lf 8560172033800502018062) (lf 7449976939) (lf 7449976939))) (node (node (lf 3154255887) (lf 98965710602256) (lf 1071971073677705284) (lf 3154255887)) (node (lf 96218744414351) (lf 138552827412566) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311307530389) (lf 5534689829625983565832) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153054011731837160) (lf 91269531746326) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 117108257235077) (lf 6641602571436743295004) (lf 9076843038133824847960) (lf 117108257235077)) (node (lf 65424767508503) (lf 1130531059214909452) (lf 65424767508503) (lf 65424767508503)) (node (lf 1008925627905638552) (lf 1044949471886901256) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 141304224686305) (lf 108862791794726) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 119307280507017) (lf 131951999451166) (lf 119307280507017) (lf 119307280507017)) (node (lf 2056363) (lf 16846094424) (lf 2056363) (lf 2056363)) (node (lf 141302345474257) (lf 114358604922892) (lf 141302345474257) (lf 141302345474257)) (node (lf 3391789) (lf 140753327095916) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13745036271621) (lf 3178869) (lf 1071975465952673840) (lf 13745036271621)) (node (lf 15637733513) (lf 117659824472116) (lf 15637733513) (lf 15637733513)) (node (lf 7047159817) (lf 138002669551686) (lf 7047159817) (lf 7047159817)) (node (lf 139104396091627) (lf 8781695092272004923406) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 783713206245908614) (lf 131951059927056) (lf 9003083072441500418116) (lf 783713206245908614)) (node (lf 35737416605713) (lf 698139315229851656) (lf 35737416605713) (lf 35737416605713)) (node (lf 9003002017000365523092) (lf 9127198728) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329415253) (lf 7969741119849947774998) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 47830836387863) (lf 100066027552796) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968320663) (lf 138002669092878) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826971) (lf 9445795890026731372552) (lf 1826971) (lf 1826971)) (node (lf 3416479) (lf 16509747248) (lf 3416479) (lf 3416479))) (node (node (lf 1302683) (lf 98967589650476) (lf 1302683) (lf 1302683)) (node (lf 12953559197) (lf 828752501791981604) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 8707754992490189996044) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 8707836070477622345764) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 872488965) (lf 3490125) (lf 972891879862108198) (lf 872488965)) (node (lf 86441664369572064459407374) (lf 117659287601196) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819226783) (lf 1044926383417786406) (lf 12819226783) (lf 12819226783)) (node (lf 15369543845) (lf 9076473702282449567758) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624500363) (lf 6641512492847125954576) (lf 8560181064089500958776) (lf 13624500363)) (node (lf 59926672416811) (lf 1490998) (lf 59926672416811) (lf 59926672416811)) (node (lf 131956429430928) (lf 138005219770486) (lf 131956429430928) (lf 131956429430928)) (node (lf 1080995317913796782) (lf 135249863294996) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 114358941221000) (lf 9297942723055982067736) (lf 8781713137456840015942) (lf 114358941221000)) (node (lf 31339638464533) (lf 1130531058946473992) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 972852292208689160) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805189939383) (lf 7969885235038023893014) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118208171532423) (lf 6641602572536254922782) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288703129) (lf 1130538756333289492) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101304989) (lf 9395634188) (lf 15101304989) (lf 15101304989)) (node (lf 3277079) (lf 13960265798) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221601413) (lf 3211609) (lf 1044936275599491120) (lf 13221601413)) (node (lf 12148056197) (lf 7896026214343152943150) (lf 12148056197) (lf 12148056197)) (node (lf 140750441922744) (lf 138004682096688) (lf 140750441922744) (lf 140750441922744)) (node (lf 16577847527) (lf 9445480641351349747726) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293082253) (lf 7822194185559232315408) (lf 9445831945212029468728) (lf 95118293082253)) (node (lf 1062952877763674276) (lf 138551351017536) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327403610181) (lf 76974940848136) (lf 64327403610181) (lf 64327403610181)) (node (lf 13577380161132323242032) (lf 936857584076898324) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 83418980732527781374738436) (lf 8855446045267516456984) (lf 1099005866386817128) (lf 83418980732527781374738436)) (node (lf 134702591025301) (lf 137998104920076) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401625) (lf 8707745983091911983112) (lf 5973401625) (lf 5973401625)) (node (lf 141304224653533) (lf 101166076067876) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 31337759285257) (lf 100066161770526) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548467) (lf 16845684774) (lf 1548467) (lf 1548467)) (node (lf 70925010329689) (lf 8560027917512914272268) (lf 70925010329689) (lf 70925010329689)) (node (lf 3178789) (lf 129756868477016) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134560903) (lf 3228003) (lf 1071965570347876400) (lf 10134560903)) (node (lf 12282290311) (lf 138550143057966) (lf 12282290311) (lf 12282290311)) (node (lf 15436669062) (lf 138002669535300) (lf 15436669062) (lf 15436669062)) (node (lf 16040943819) (lf 8560181040999756775438) (lf 16040943819) (lf 16040943819))) (node (node (lf 81604190059559036492267526) (lf 100065222246416) (lf 8560262135479863541828) (lf 81604190059559036492267526)) (node (lf 855780147877691534) (lf 9298240000213807661152) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007239381) (lf 936830095480487944) (lf 134705007239381) (lf 134705007239381)) (node (lf 1153054011597586640) (lf 108861718052886) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 117110136348821) (lf 94568469331996) (lf 9445795934007196483672) (lf 117110136348821)) (node (lf 101717107957927) (lf 1098963530625744908) (lf 101717107957927) (lf 101717107957927)) (node (lf 778333) (lf 1107999866670202888) (lf 778333) (lf 778333)) (node (lf 141304157569248) (lf 130853024677926) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 119309428007061) (lf 1294366) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362575925) (lf 15973179502) (lf 4362575925) (lf 4362575925)) (node (lf 1153045214564942040) (lf 1098955282677366796) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359023) (lf 140753863966836) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9731907719) (lf 3211639) (lf 1062977062656868400) (lf 9731907719)) (node (lf 15637880969) (lf 131953475846196) (lf 15637880969) (lf 15637880969)) (node (lf 7315628101) (lf 1130533262130511942) (lf 7315628101) (lf 7315628101)) (node (lf 132507057823917) (lf 9445804900524521013262) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 26939175854093) (lf 6420169582758764707864) (lf 1044949476047650886) (lf 26939175854093)) (node (lf 11216124835161333678124) (lf 738675560167014408) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 48934106488855) (lf 13959757832) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664576213) (lf 972859988790083606) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 47832447049751) (lf 9298023790048298139676) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 1071934784895041550) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056395) (lf 7231763265011608305676) (lf 2056395) (lf 2056395)) (node (lf 3547567) (lf 13960151096) (lf 3547567) (lf 3547567))) (node (node (lf 10478164980977407000588) (lf 7896026213243641315372) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16980091061) (lf 891802896575283236) (lf 16980091061) (lf 16980091061)) (node (lf 7047258149) (lf 1044949472155336716) (lf 7047258149) (lf 7047258149)) (node (lf 3359035) (lf 9445795905419894161444) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1409392645) (lf 3457359) (lf 1098992669428711462) (lf 1409392645)) (node (lf 999903581552459926) (lf 131952938975276) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11806208975238779568176) (lf 138001057775664) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986815079) (lf 101164599672846) (lf 7986815079) (lf 7986815079))) (node (node (lf 24740957921293) (lf 5829873768000938803216) (lf 972891881070067768) (lf 24740957921293)) (node (lf 59926403915789) (lf 9298113881832055013440) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839167571) (lf 1130534362850115672) (lf 5839167571) (lf 5839167571)) (node (lf 131407344877742) (lf 114359141793812) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161191059) (lf 98966247473176) (lf 9076870049835984470086) (lf 14161191059)) (node (lf 64324987297813) (lf 1130537656016338952) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571270) (lf 1098953083654111240) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1112522164304265398) (lf 1044949472826425366) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7895918115861830975622) (lf 9297933719155262193694) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516157) (lf 738675561106538518) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 13959790604) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 130855172161606) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7231862348606289805445) (lf 3473755) (lf 114362363183152) (lf 7231862348606289805445)) (node (lf 125906229502117) (lf 7822284274044454305838) (lf 125906229502117) (lf 125906229502117)) (node (lf 15302557893) (lf 1130511270958104632) (lf 15302557893) (lf 15302557893)) (node (lf 16577781927) (lf 1062927584633159694) (lf 16577781927) (lf 16577781927))) (node (node (lf 774698310208405636) (lf 94567664025616) (lf 8707755023276515573828) (lf 774698310208405636)) (node (lf 1062952877763625100) (lf 131955623329876) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102762974726248130400632900) (lf 936825697433911304) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107217) (lf 972891878654148628) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117108257235091) (lf 131951596797976) (lf 1099008065410072684) (lf 117108257235091)) (node (lf 9002857885867424759956) (lf 1130511268005314572) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288921) (lf 936857583271591944) (lf 6510288921) (lf 6510288921)) (node (lf 9445872513900345000124) (lf 118758262374436) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10330428896601853558792) (lf 105563719991326) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564851) (lf 16845832248) (lf 1564851) (lf 1564851)) (node (lf 1585337444088922204) (lf 7305658327697637818380) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3309861) (lf 140751984918616) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3342697) (lf 127557308317744) (lf 11208351879)) (node (lf 127005875364007) (lf 100067638165556) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047012421) (lf 1130533261996294212) (lf 7047012421) (lf 7047012421)) (node (lf 7584194667) (lf 1044949472289554446) (lf 7584194667) (lf 7584194667))) (node (node (lf 96216999387271) (lf 116557896908816) (lf 9076770969544670511172) (lf 96216999387271)) (node (lf 1071961176664227982) (lf 138554572243056) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704738771093) (lf 82472499068936) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577896691) (lf 129752439291926) (lf 16577896691) (lf 16577896691))) (node (node (lf 7822230220957885309074) (lf 95667980976156) (lf 9076897081329353392216) (lf 7822230220957885309074)) (node (lf 105015777091735) (lf 9530466318) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827037) (lf 8781623031379431981064) (lf 1827037) (lf 1827037)) (node (lf 141303352131776) (lf 13153894448) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 972878684850667668) (lf 7822203208151649861676) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4094074925) (lf 16510050422) (lf 4094074925) (lf 4094074925)) (node (lf 1594336947366314084) (lf 7305793435686459179020) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3244337) (lf 8707691955289546227748) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10268778629) (lf 3449251) (lf 1153049056546455600) (lf 10268778629)) (node (lf 1044936279761125512) (lf 8855301946572114755638) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 182526178525196) (lf 1130534361642156102) (lf 182526178525196) (lf 182526178525196)) (node (lf 9298240007368016167084) (lf 7969669061156398088212) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1224988445433233416) (lf 85772107743256) (lf 1107999870830952518) (lf 1224988445433233416)) (node (lf 3691421747) (lf 85221278351368) (lf 3691421747) (lf 3691421747)) (node (lf 65426780905495) (lf 130851011411976) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461493) (lf 1107967979624464406) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100615582834835) (lf 116558702215196) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558581) (lf 738675560972320788) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321749) (lf 9002650696090946486284) (lf 6510321749) (lf 6510321749)) (node (lf 3293449) (lf 134152767569976) (lf 3293449) (lf 3293449))) (node (node (lf 103914386137229) (lf 7822284272944942678060) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 1062939682415673380) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 8707836057283482812428) (lf 7852564549) (lf 7852564549)) (node (lf 3375425) (lf 114360349753382) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 1138821) (lf 3522881) (lf 9445561719338782097446) (lf 1138821)) (node (lf 990895282651873420) (lf 8855392013067104190508) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228309023) (lf 1130504672680280102) (lf 4228309023) (lf 4228309023)) (node (lf 15638241477) (lf 81373390077966) (lf 15638241477) (lf 15638241477))) (node (node (lf 2885804043) (lf 3416479) (lf 7305793459875714990136) (lf 2885804043)) (node (lf 11611234443) (lf 116560447045686) (lf 11611234443) (lf 11611234443)) (node (lf 183624750645262) (lf 138003206504536) (lf 183624750645262) (lf 183624750645262)) (node (lf 1957999) (lf 107762072190996) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059469) (lf 94568200896536) (lf 9002983994349209714758) (lf 114908697059469)) (node (lf 16308936883) (lf 1130511267736879112) (lf 16308936883) (lf 16308936883)) (node (lf 119311441748119) (lf 747672308155727880) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135041812513849524) (lf 9076626829067826954262) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 100615582834823) (lf 117658213859356) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719541) (lf 882790749048438804) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369941) (lf 7305577262904345001996) (lf 8389369941) (lf 8389369941)) (node (lf 3408145) (lf 118760409858116) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630814725) (lf 3391829) (lf 9445777892120896274470) (lf 4630814725)) (node (lf 1315106070263595045) (lf 138550008840236) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 11806492703664571351088) (lf 16846028848) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7449927719) (lf 127552879132686) (lf 7449927719) (lf 7449927719))) (node (node (lf 3020136461) (lf 85771570872336) (lf 1107999869891428408) (lf 3020136461)) (node (lf 95119232770189) (lf 117660629778496) (lf 95119232770189) (lf 95119232770189)) (node (lf 16309215443) (lf 1071984265065775208) (lf 16309215443) (lf 16309215443)) (node (lf 70926084202601) (lf 8781478922788425629716) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1220629) (lf 105563317338136) (lf 1062968273274765400) (lf 1220629)) (node (lf 101716973740181) (lf 698140415009931276) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798001593970114710) (lf 7969822176946659196936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056427) (lf 9002983967960930648086) (lf 2056427) (lf 2056427))) (node (node (lf 1253401) (lf 95668115193886) (lf 1253401) (lf 1253401)) (node (lf 516139) (lf 891797948437413910) (lf 516139) (lf 516139)) (node (lf 6376054815) (lf 140746884644876) (lf 6376054815) (lf 6376054815)) (node (lf 3522845) (lf 15570960488) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764803079) (lf 3440993) (lf 1098986069003108400) (lf 4764803079)) (node (lf 1324114369164197927) (lf 116559910174766) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1630279) (lf 1130531062167699512) (lf 1630279) (lf 1630279)) (node (lf 16175145191) (lf 7305793436785970806798) (lf 16175145191) (lf 16175145191))) (node (node (lf 25839664226315) (lf 9297942718657935556624) (lf 972891881875374148) (lf 25839664226315)) (node (lf 61026049777679) (lf 138552693194836) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726248130400518164) (lf 7231763262812585050120) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507057856721) (lf 8560262109091584475156) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 99516339658901) (lf 86871887822876) (lf 1153056758496755830) (lf 99516339658901)) (node (lf 31339772796967) (lf 972862741059141644) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709622493337) (lf 9002902895471056437256) (lf 123709622493337) (lf 123709622493337)) (node (lf 70926889525313) (lf 11140464678) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 101715094462613) (lf 8265105202209998159902) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466523) (lf 1704091) (lf 1466523) (lf 1466523)) (node (lf 141302345490641) (lf 828739301008605196) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309863) (lf 140753058660456) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7305658333200028598407) (lf 3408241) (lf 140751448047664) (lf 7305658333200028598407)) (node (lf 15637733541) (lf 7896161325630509187124) (lf 15637733541) (lf 15637733541)) (node (lf 7047159877) (lf 1130538759554515012) (lf 7047159877) (lf 7047159877)) (node (lf 8389501029) (lf 8707836058382994440206) (lf 8389501029) (lf 8389501029))) (node (node (lf 711647915559436422) (lf 123154966773776) (lf 8781713136357328388164) (lf 711647915559436422)) (node (lf 35737416622097) (lf 1130480481410842632) (lf 35737416622097) (lf 35737416622097)) (node (lf 8117540287063797563540) (lf 7969669054559328321544) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16309182643) (lf 747680004737122326) (lf 16309182643) (lf 16309182643))) (node (node (lf 17044108140563) (lf 7084369465202851627036) (lf 9445804952201567518828) (lf 17044108140563)) (node (lf 100617327796375) (lf 1130511268139532302) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827027) (lf 9445777875628221857800) (lf 1827027) (lf 1827027)) (node (lf 3227907) (lf 15838576688) (lf 3227907) (lf 3227907))) (node (node (lf 253979) (lf 7822230229749414133804) (lf 253979) (lf 253979)) (node (lf 8389107741) (lf 17181925504) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 936857583540027404) (lf 1990887) (lf 1990887)) (node (lf 3424565) (lf 8707755005684329529380) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 7969885243834116915238) (lf 1204363)) (node (lf 10551960965571011592206) (lf 8855401020266358947884) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575583) (lf 1130512369261789222) (lf 12953575583) (lf 12953575583)) (node (lf 15906676901) (lf 7305586271203111387150) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624254603) (lf 3539325) (lf 9445615772429915291704) (lf 13624254603)) (node (lf 15771984011) (lf 131953610063926) (lf 15771984011) (lf 15771984011)) (node (lf 16107962577) (lf 130855843618926) (lf 16107962577) (lf 16107962577)) (node (lf 132507192090799) (lf 129752305074196) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 936828446616682632) (lf 6715398552731947221016) (lf 8781695123058330501190) (lf 936828446616682632)) (node (lf 1089971177462849682) (lf 138002669043720) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 119311441649815) (lf 882780298319101960) (lf 119311441649815) (lf 119311441649815)) (node (lf 1684411689229664342) (lf 7969876227838769135638) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 118208171532435) (lf 1277980) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288719513) (lf 1130522263658627092) (lf 106115288719513) (lf 106115288719513)) (node (lf 8389369885) (lf 7969669056758351577100) (lf 8389369885) (lf 8389369885)) (node (lf 3195157) (lf 134153572876356) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 882806686598234160) (lf 13221568645)) (node (lf 12148121765) (lf 98967723868206) (lf 12148121765) (lf 12148121765)) (node (lf 1153027620231151800) (lf 138004279394352) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577798375) (lf 135249460641806) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049483) (lf 86871082516496) (lf 8781695115361749106744) (lf 95118293049483)) (node (lf 130304812884133) (lf 131954281152576) (lf 130304812884133) (lf 130304812884133)) (node (lf 1744981) (lf 1153059509289091182) (lf 1744981) (lf 1744981)) (node (lf 62129722695729) (lf 936856484565254164) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 46731190542357) (lf 116558433779736) (lf 1153040265822339160) (lf 46731190542357)) (node (lf 103916265447573) (lf 738675560435449868) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106603545) (lf 936856483759947784) (lf 48934106603545) (lf 48934106603545)) (node (lf 114852675792889672121417788) (lf 9076897045045469675542) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 31337759301641) (lf 98966650126366) (lf 31337759301641) (lf 31337759301641)) (node (lf 1007659) (lf 1130534358420930582) (lf 1007659) (lf 1007659)) (node (lf 14967038111) (lf 7305649320498383061004) (lf 14967038111) (lf 14967038111)) (node (lf 3473695) (lf 16510484598) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764917767) (lf 3539297) (lf 972886377069330480) (lf 4764917767)) (node (lf 12282355879) (lf 123156980039726) (lf 12282355879) (lf 12282355879)) (node (lf 127008023044231) (lf 891820488761327684) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040960235) (lf 8781532962685419290638) (lf 16040960235) (lf 16040960235))) (node (node (lf 25840603750411) (lf 98965710602256) (lf 1098992671441977412) (lf 25840603750411)) (node (lf 131403384971407) (lf 1753174) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704470319301) (lf 81372987424776) (lf 134704470319301) (lf 134704470319301)) (node (lf 1085498367919587536) (lf 10066722838) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 117110136316053) (lf 7084324429206577840156) (lf 9445777919608686968920) (lf 117110136316053)) (node (lf 65424633159703) (lf 1062934733606715404) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311374647448) (lf 1062963870396416008) (lf 119311374647448) (lf 119311374647448)) (node (lf 141304224686273) (lf 13960003622) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 119309428007063) (lf 9298239963929923944478) (lf 119309428007063) (lf 119309428007063)) (node (lf 2056347) (lf 15570526312) (lf 2056347) (lf 2056347)) (node (lf 141302345441489) (lf 972854491231944716) (lf 141302345441489) (lf 141302345441489)) (node (lf 3457325) (lf 135255903092846) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1677860873) (lf 3195253) (lf 1098997064119550000) (lf 1677860873)) (node (lf 12416491657) (lf 117659824472116) (lf 12416491657) (lf 12416491657)) (node (lf 1477237858288320580) (lf 972886381565771846) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 132507057873069) (lf 9445777878926756741134) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 783713206178758790) (lf 138548129792016) (lf 9445804930211334963268) (lf 783713206178758790)) (node (lf 62126769446957) (lf 698140414741495816) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002018649834291348) (lf 101164197019656) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 68727329169461) (lf 828744798566744086) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47832447000599) (lf 7822284264148849655836) (lf 47832447000599) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 1130522263255973902) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728715) (lf 9445804897225986129928) (lf 1728715) (lf 1728715)) (node (lf 3449251) (lf 17180917808) (lf 3449251) (lf 3449251))) (node (node (lf 1269907) (lf 9297969755648862617644) (lf 1269907) (lf 1269907)) (node (lf 16980123837) (lf 1130504672546062372) (lf 16980123837) (lf 16980123837)) (node (lf 7315726437) (lf 9002902897670079692812) (lf 7315726437) (lf 7315726437)) (node (lf 3424567) (lf 8781623046772594769956) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1409359877) (lf 3539277) (lf 1044949473900167206) (lf 1409359877)) (node (lf 105014031999119) (lf 8855446056262632734764) (lf 105014031999119) (lf 105014031999119)) (node (lf 864796144030826654) (lf 1130533259983028262) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9003074085041038983332) (lf 90169483231246) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7453250302387237781643) (lf 7822104113566684741648) (lf 8707755016679445807160) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 138550679928886) (lf 26941055082509) (lf 26941055082509)) (node (lf 131956429430928) (lf 1044953871208480856) (lf 131956429430928) (lf 131956429430928)) (node (lf 1080995317913796782) (lf 140747421515796) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1543675923) (lf 95667712540696) (lf 9003074066341757288518) (lf 1543675923)) (node (lf 64325255864357) (lf 1130533257969762312) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164759) (lf 1044909887320358920) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805928259798) (lf 8560181045397803286550) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 118209782210711) (lf 7084324430306089467934) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416622745) (lf 10403102742) (lf 12416622745) (lf 12416622745)) (node (lf 16980353237) (lf 101164465455116) (lf 16980353237) (lf 16980353237)) (node (lf 3375385) (lf 118760544075846) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074183301) (lf 3277145) (lf 1062950674377408560) (lf 11074183301)) (node (lf 15369412773) (lf 8855256906177794457646) (lf 15369412773) (lf 15369412773)) (node (lf 140750441906360) (lf 138005219033136) (lf 140750441906360) (lf 140750441906360)) (node (lf 16040911047) (lf 828740400520232974) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049477) (lf 8855211853688846254096) (lf 936857587298123844) (lf 95118293049477)) (node (lf 1062944631225090188) (lf 117661971955796) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972254741) (lf 630578717843881992) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577380161132188991536) (lf 7969885233938512265236) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 83418980840614172431630340) (lf 123155503644696) (lf 1108013065641574504) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 828747552983023628) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288981) (lf 8781532959386884407304) (lf 6510288981) (lf 6510288981)) (node (lf 141304224653501) (lf 107763145932836) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 48929945329673) (lf 9297978755151535980574) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548459) (lf 1269808) (lf 1548459) (lf 1548459)) (node (lf 12987084341976450695256) (lf 9002749775282748817420) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3195173) (lf 130856380121176) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208302727) (lf 3342691) (lf 1107994367903711280) (lf 11208302727)) (node (lf 15503646887) (lf 1425454) (lf 15503646887) (lf 15503646887)) (node (lf 126458200121478) (lf 972885282054144068) (lf 126458200121478) (lf 126458200121478)) (node (lf 15772246187) (lf 9076689875064563744782) (lf 15772246187) (lf 15772246187))) (node (node (lf 87420906365067) (lf 8855301925681393827856) (lf 8707836088069808390212) (lf 87420906365067)) (node (lf 1071961176664260774) (lf 131956428636256) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510599237781) (lf 7969660047360073564168) (lf 121510599237781) (lf 121510599237781)) (node (lf 1990771) (lf 13959872534) (lf 1990771) (lf 1990771))) (node (node (lf 117110136283269) (lf 7084333436405832597532) (lf 9003083083436616695896) (lf 117110136283269)) (node (lf 101717107957911) (lf 1130537656284774412) (lf 101717107957911) (lf 101717107957911)) (node (lf 761939) (lf 1153035862943989768) (lf 761939) (lf 761939)) (node (lf 141304157569216) (lf 135251071254566) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 119309428007049) (lf 138549069316126) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362575917) (lf 15972917358) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214564942032) (lf 1152998479011119116) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506479) (lf 891802890870849572) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10268778631) (lf 3252619) (lf 1071984262045827120) (lf 10268778631)) (node (lf 101166211170440) (lf 138550545711156) (lf 101166211170440) (lf 101166211170440)) (node (lf 7315431437) (lf 1071965570347876379) (lf 7315431437) (lf 7315431437)) (node (lf 139104396091565) (lf 82473304375316) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 26939175854089) (lf 7084252369413516525592) (lf 1062963874557165638) (lf 26939175854089)) (node (lf 11216124826914795126800) (lf 1130493675550572552) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 65426915254295) (lf 118756383326216) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664576181) (lf 1044917583901753366) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84023517438318590189256710) (lf 105563585773596) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651826838) (lf 1130534357884059662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1663131) (lf 7305550241306580729868) (lf 1663131) (lf 1663131)) (node (lf 3178761) (lf 118759604551736) (lf 3178761) (lf 3178761))) (node (node (lf 10478164998020038606868) (lf 100067101294636) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12684992669) (lf 1130512369127571492) (lf 12684992669) (lf 12684992669)) (node (lf 7852630117) (lf 1062963870664851468) (lf 7852630117) (lf 7852630117)) (node (lf 3391803) (lf 9445804912619148918820) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 2483134469) (lf 3490127) (lf 1107999868683468838) (lf 2483134469)) (node (lf 999903581552459918) (lf 9298239971626505338924) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 96718788228421268288241712) (lf 107762541953072) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7047274567) (lf 107761669537806) (lf 7047274567) (lf 7047274567))) (node (node (lf 1946296333) (lf 6346382602065745772560) (lf 1044949475108126776) (lf 1946296333)) (node (lf 90671650296583557193433100) (lf 116561118134336) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12470512451469814947858) (lf 1130537661385048152) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 1974385) (lf 972858889278455828) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 8264961083723387158552) (lf 9445804931310846591046) (lf 12013723795)) (node (lf 93089501971846011145191444) (lf 1130538755527983112) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8191327264458147414166) (lf 1107960283043069960) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805122822326) (lf 1062963871335940118) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 7896026205551489900690) (lf 94568603549726) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499763) (lf 1130494776001740822) (lf 499763) (lf 499763)) (node (lf 6510338135) (lf 118756651761676) (lf 6510338135) (lf 6510338135)) (node (lf 3391773) (lf 134153707094086) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3539291) (lf 972885277557686320) (lf 1105927)) (node (lf 125905692565637) (lf 8855301942174068244526) (lf 125905692565637) (lf 125905692565637)) (node (lf 14228693124) (lf 891813891691561016) (lf 14228693124) (lf 14228693124)) (node (lf 15503777959) (lf 1152999578522746894) (lf 15503777959) (lf 15503777959))) (node (node (lf 774704907479523466) (lf 7084333429808762830864) (lf 8781541999571487998020) (lf 774704907479523466)) (node (lf 1433647) (lf 9298239993616737894484) (lf 1433647) (lf 1433647)) (node (lf 102762089264516544363790356) (lf 7969624018563054534664) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363561) (lf 1044949472692207636) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 99516339626131) (lf 138548666662936) (lf 1099009164921700462) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 891797947766325260) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691792317210438565912) (lf 7969885227341442498568) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 9445872513899808129212) (lf 129753378816036) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10330573028832560988180) (lf 9298023791147809767454) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564843) (lf 13154607172) (lf 1564843) (lf 1564843)) (node (lf 1585337444088922200) (lf 7969741114352389636108) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 3162407) (lf 129757942218856) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 129756331606064) (lf 13355835527)) (node (lf 127005338427527) (lf 7822284277342989189172) (lf 127005338427527) (lf 127005338427527)) (node (lf 4765294601) (lf 1071964473856475204) (lf 4765294601) (lf 4765294601)) (node (lf 8389501035) (lf 1062963870799069198) (lf 8389501035) (lf 8389501035))) (node (node (lf 96217938927759) (lf 9298113855443775946768) (lf 9445705851019532632132) (lf 96217938927759)) (node (lf 8781505959233624260750) (lf 1966192) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206597) (lf 6124994647185017716744) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662547) (lf 130851950936086) (lf 16443662547) (lf 16443662547))) (node (node (lf 7822230218758660702340) (lf 7084360458003596869660) (lf 8781713156148537688168) (lf 7822230218758660702340)) (node (lf 135802505339063) (lf 16845488142) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810643) (lf 9002983960264349253640) (lf 1810643) (lf 1810643)) (node (lf 3162371) (lf 13288128560) (lf 3162371) (lf 3162371))) (node (node (lf 7969822186296669536392) (lf 8855220876281263800364) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4094074909) (lf 16846340214) (lf 4094074909) (lf 4094074909)) (node (lf 1892581) (lf 936856484028383244) (lf 1892581) (lf 1892581)) (node (lf 3309873) (lf 9445561718239270469668) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10268844169) (lf 3187075) (lf 1071986461069115440) (lf 10268844169)) (node (lf 127555698213000) (lf 105565330604086) (lf 127555698213000) (lf 127555698213000)) (node (lf 182526178721804) (lf 1130537660177088582) (lf 182526178721804) (lf 182526178721804)) (node (lf 1080994218402152620) (lf 9445408587055846572052) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10035244958226898321416) (lf 8264852997332330070040) (lf 1153035867104739398) (lf 10035244958226898321416)) (node (lf 3691405331) (lf 74775045472264) (lf 3691405331) (lf 3691405331)) (node (lf 103366625961301253300994070) (lf 134149546344456) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664330421) (lf 1153003976569258006) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118207768879251) (lf 9298113862040845713436) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772813337) (lf 1130493676355878932) (lf 31339772813337) (lf 31339772813337)) (node (lf 794717) (lf 9445372553860781031436) (lf 794717) (lf 794717)) (node (lf 3391755) (lf 135252279214136) (lf 3391755) (lf 3391755))) (node (node (lf 121506572181645) (lf 8855301941074556616748) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592311) (lf 1130533259848810532) (lf 4362592311) (lf 4362592311)) (node (lf 7852564517) (lf 9002983962463372509196) (lf 7852564517) (lf 7852564517)) (node (lf 3408193) (lf 1107976775717486630) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p40512 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x218c3ca434380be115219fc343076a0cfa974c5910b56174a973c1850b5e1482972c1490b3213a2971c50d08a11c3e2ee870f10a6220443a4a638c0e192a4f2d2e114c60f944f252e187b60f541eb89ee8347068c74281b71eed068e0da81bb1d19067e0d1800d033d4b7e20185a3232d1c2e3858e8d1eee06ac76c470b8e163a140d98e768e1706e40d68ed08e0f04640ac46858e16178c38346818d0a178434052dd8e9a175a96dc7210b160284932866905464b6644587cf90d61f3a96bc203023246a296ac7570bb11f4e40487d2a5a7185412052d189a215e2967c08b01714b3636e8704a5971b743088704843f0ee41d985ad043d0d661af835907a14b26209841504c14b1e208836ea58b04640ce52c38bbe178434a52c1819a1a2c73052bf803e0a7411452bd8232057a95dc15506794ae604580e8a56f022c07252b5811602f2959c7230eb11c7e8ed87088e371c6c2f3871ea563417c83086a120b946e60f691b90af14aa60a092a8a55f18f413045db881a481a2ecc5db0aba17623f7c87d0fdd4ab62f184ab088a16640a084e8a5571844222859909c6109a954c599084d4a9e1b2851e840f07ac10352a58b5a174a951c08b01754a860f881eb01754a7e25186e890df2204437529d8116039a94dc32702b14a661438010a52f0d2c1255295881a10b2438c7bb10c621c2949c30307a14a461dc83cb05654a3e31c85eaa51b1a643bb528b8242141c256528984de0aca3dbc7b711021de23eec8770fb94a1e34c8858a50b21fc3ec5283801a003c0735281850a0b525c9cc4b062a2e4a414c87d105149fe0178442910b100420f476d910a1db493ec8450b75361600f80271b0949ee02a80808d2f0b5434b52798c5a192a93bc7250dbe15e293ac3150bea008c11547f1870a1efc43f87f0a4e7367407a8e22a4e31bfc39e526f8232056a936c57f08f5030e0c285af044102fe05f80070185468620991a0a32f465c2dd526b83ce101c0b58210a4d3079c20480d30425491e2009246a4cf1bec37a85eaa4cb0f94334872ea4c70f6c2c0859f24c316f48cbc4230edf212c4268804843b07b410e473f8afa14dc2db45018b1619848cb44378a021dbc3d641638e461cf439f86dd0c1617aa0aec15d0012058a21ac437076610d292fc039087d4976254800d24b7148428f863b08a91d963bc876380061d943b152598caa11ca92bc08f0179481603192048f3721f43cd52058a36481292ac6070879494e2fa8228a4a313742a6524f8a1a115a26fc4cf09be15e2926c30b07a1492e1818370a49300e40af524787b6108a922d2330fe5490e007819ca48304640d0523f8076004291ec60d087948ee306844496ef0a14159478f91021e3a5b9cb7716e615e291cd23310b548de30a803b088148d641a923391021eda918c50f08a548be3188454a45b143c22b522b82360f42914c037066e057a04bc1f1012d20de4318836905f024c07347a9905e1ea2913c637244b18fc16b5223846200423bac7b30b7a1dd44275221801e0692906d20d0f51487e243921d8ee21eba90dc00f033548663278692a42f206444152158c7e1152909c11f0335484608c819aa2fb16548be520f87ee0812906c8911085482e0a981410021482609e814d0021481e14282da840b166410252058c761162901d1f30b79480631f8458a3ff18fc13051fd87da10ca3c0c8770f0147ee1f78432a3f30e644a051f183d647c23e5c7cb1033224440c479190c61e4242fc87710bd47de36e8702a3eb1c8c39f481d8f3e21123b8c77110391f3644387cca3e7464c422482f9122220a3b7c76f105d47a60f591e8a3e30fb410351ef87d647228f6c7e710fa1e828f4c59b23d147ae0f681f101cd47a61fd8206a3cf1f9c43e8888a3cb3efc3528fc0a3c70a1416b51e18c5e192a8efc6050e0a179c32551dd8bbe1c628edc5e70bd21a4a8ecc5df0bc21a4a8ebd1791119475604c865b2391474e31a871890d31dc443451b787c646da8e8c3eb0859473e1cc842ca39b0e548c251cb86f20f1416f51c9850a0ae28e3c3b705ad469639091a4a38b016c07351c3a35a10828e0c7ff0f3f221c3cf51bfa35a107a3c5c80502021dce3b9878aa37b08bc1f882b2a377038c10f51b9824208723f2c8870fc946561f2858f22ed1ade8ca86b6a36f163c331872ea36b0c0c8d9c28507e20f428d8c1e50b1e07da8d7c127037d46b68c987fea3570fcc0a38426a353081c10183f302bd469e1c881e0a34b163c39651a3829e078a8d0c1ed030608728cfc6050c95214630884428d371ed434cc87f0f7d03b634c85e50d3503ae075800b01d9201e3ba88068ec31d8442885dc90cb01dc0c381e08fab10343ab42cb8596219444887d4a33b0464008519b83da087a8ccc4a109d1465e35a872f232b219c8c9c8871109464602980e6a31f079c17984030846084c8c6c7fd231722443d447b1909a1ec28c4c0990571461e1c9918587d210b28c1c28523030fc415a517f8bba216443f8850a2fb0fdc103517b88020f640f282e10846027440281f922f31dcc3d2517783ca02740fc9175820245ce3cf88870f0d45c6053809f117145be2d085bc840b07ac0a48204884f07ac1024425884e0e7421245c183ca160c1ec81f68b7f079c2d18403042115562e085550b7d45b61c083ff084945ae32c83cb0af1) (ReplayFast.packedGroup 6 0x504e2d7919aa8230f44a07c6e1061d4c460189310a81b00d421f540b8bea4f82a00c6152801502620591cc85230a441e854078bd21784384540582320cc40af54038a1e4802a00c03b08854ffe28485030af11e463c8822aa7fb136c92f53fb8c0e4cb2271c03909c54fe623f93f790261fe29fac5ff27c14c0e3139302a7e70de41cd53f180ca48ba9f6c31727d94fbe031922ea7db17fc11553eb86060dca9f4c6310685491692283848f231e4409b53e782124d8c04053e5839a49ea9f1c04b0d364c229f0c01f052e08a29efc025062a08aa997c04d265d4f76287938aa7b7157429053d98bbe11529ebc14f23314f560bf8124a7a710348c353d18ace174a9e7c0510c564c0a9e6c04b0582188494253918c5a4e429e5c02d056d4f260b3875ea78f0fac21693c5877e0ae23c8c7910f754f0e26e815ea7830a4c97a53bf91c6239429588dca77b0b4c31c82608de3135c37853bb871e10b29d5c2ab0ca64eaa9dcc40b085d4ede2dd87e110894ed61818338a7670a342f553b1824a00429d7c4f70e214eb62f2867aa757023414853a9881e10ca9d3c56709cd4e962c98738a7470edc1035357809a4d5a9d0c59109cd4e7e0a18124a73b0ecc1bc539b8ad2175a7f2c6210c563f929ccc3ed084d4e5e2078218a72b023c05d5393860a04929c8c6bf0c954e3e317933ca71b16b410d44e389c621429c5c05908a54e2602c8890a70f00bc9c2c60708814e0e5fa8bf70af1472e20891caa7030f141bc537f8ed61f1a9bec08f24b14d4e2f88644a673012c9a952db8c6e115a96bc8590c894ab63df8244a53718342205271888213b2932c0ab0021498e8ec9278a377476c9b351b78ea610d28d4c41322ef16b48cd516b8b2a080a001c791000522463188456910f07ac96b45018e421402440c74924c521fe0f591a890fb0f8c8bb487987ca4b6a435c0092559218e393916a90af01049a94855808a4c22426c0512671212e08d929a90831c84932483f8e4649c20fbc1e503ed08360f3820c8427079c10947318e421cc20fcc1e503f107ee0f281fa83eb07940fa421583ce0852108c1e70421083e0f3820e907b10548dd48098e4246da396c7210e591cbe390872e8f6720243d947a790121e9a3c6c8090f1920ee426884a90572134415481f909a207a40ac84d10291dae420876a902721ac409478990d61e223f3c87d0fcd1f8644387e08ed3221c3b44089910e0222407c887101d1fde44887f68fdb22443f6483990c621e2180c8810601127e43f849e8ebf21fc3af45dd90ae1772411c8550bb9156e41f855a8ff320f42ad47f79072156a3f0c83b0ab5127e411849e87631fe41d847698fee0ec2180c7e10601000e3b480028ecf1d9c001475f8ebe000a3b5c76b00054cce0f59332a6f718dc228530583aa4c12974c54125d11dfe028877ea53f1c9494f52bf8bf64afa6c2c0231b09030e0f680c2a4d316a493451d1881a4742918c063246148b6031922ca2fb07ac8be412583de0492374c7250dd108060f58200840707ac101420983d6082232cc7270cb11cf6391873c8e771c8c39d47398e461ce210dc1ed043508860f68220843307b410c47418e461d028d2c3e7234947fe03291fea6f30f141df8370a6ef128428e537582f600429b9c69f0d250af606b8010856f0adc1db82bca6e31d8c42d40b9801e02e29b7c05926db18dc22a52f78a1a4bda9b5c64f0cf546d6306932c8ff710448da47a58f4a0ec442687f88f931fec3e453698abe14721aac35507a14d9e31a8716a6cb024c0745363800e03a2971c63b25c54d864228827910e209a9afd1c108394d7693b8579024212b29adc06524014b4608e857889c313849685359858e09229abc621265d4d56030836d255d4d4e3109308a6a3023c2bc534f80be11629a6c6510af105e608b81ad02f14c9628c9324a64f018c99346f1899a15e232fc65f0de14bae02692eaa69718c49a4c05908a921de29b892c8f0721fc3c1486190ee21829a3c7bf05ed4cae0e7932aa68b181c3fa53438e562ac23fac4db26151e5644887f507611dee3ca88630ef54d063188a62a67f045c0d684b7004a04da99ec6dd0e2d4cee301864f0d7219fa99cc3490efd4cde0e9933580560202990c71126421f22277c4dd0aa513ae275855f09dd4cce2cc8202a50b092417c87bfa50a1efa998c3b705a91e4e43f8792a65f0d24125532d806a1102995c51106ca067a197c33509ba1c22193c32f064e0f42994c11702f14c9e318922ca64b144c2bc524f8c5e493a991c6e107a14c863fd887a90a7220442985dca63f1a2c56f487390fe21ca98ec00f01814c6e02292978c524a5a98cc64f0cfd49060e39240a62f149433d53158f3e1eaa989c28d07a14c460fe8160a61f18a41a7824aa61b1814384530b8072110a3bfc62b049502263bf8088a6130b04124485d90ba1f223f8c34906321fc49765307800a184426c8442a60b001400684dd066a057a285c50b0a0e15e2981c2c3049114962f487028a47148c2b38524a603019490a52ff8a864bf62508520a5f7184426c927ea5f30d3c976485d8ff621743224db1803200546d8477d90821df297bc63b06ef016422b437586ea0ef41bb52f58052041495a52f38e060c1c34252f1801200140cd52ef800a0672976c621009a092a975c11703560d2412581790f8a)) (q (ReplayFast.packedGroup 6 0x2d660229302966f19343528b2f0bf6004c11487bd0efa1ed43c983b9078e48045a5863304d62cdc5ac87610dae17ac302864916aa0cec18b89ea96b3188c3128b59167e493c9f48b47164206eca15520188d611942368b39167e2d1c01c9403240247fc5918b2709e20d14994c04303524ca260ccc19165156360f881ed2b253066ac7802f17fa2f543528b4f03e207b460c92bf0f721f7423b95952b12564c5b25589858a03d417b4c19805e11dc5f84bfd97aa563c352802d03e207bc91f8bfd053611dc58280f9183230241618627008a0bdc3df8248983307c40f7923f04c6099c62d83c1078e11942368c4f18ae47fc900863f245a14341b94bfd806e00b40f881ef247e004c59c8ae516462ff459982672b122d2a5fec1f103da0b0c313804504921f1c3be8469168e03bc590848328562cfc0d49231164d2d3e5fe958d169d2ff614b829b17f92d865b082c5058230625b0c5770ada15942b98b6116e70b0c5b9559b83e207b4077559987b2565e2018420ab2b2d0c23b8c52ab2704240725591a466216c322558f83de07c4008558d85322cbaac5c0f123d556260f881ef247e2ce4016846b15c9561e0b6820e907f165c1fa883eab0b029c0fc5583849e0e4413f5581829e0e5c0ef557f8afe029c0fc94572ad155f6306860b09c955ee3a4858123861cbaabcc2530c8155de39386550af155d62cc8093011615e41dd8206aae7160ca3f5571a3d200c4a87556f831e0654008556d866e549aab5c28b05b555a62bf847eaacf19cc33685eaaacb1bdc37e85eaaac7104c2d78197043955862cf8aa6aabf179c2ef8708aabb160caa3555b8826060c10c55598b5e061410d48318ee220c2aabc5af030a0872aaac41303260862aa9c5a12aa3160caa3954f903a16f23c6c55502021e34427554d8ade15a4290554b8426552690685baaa33150ca8c554787c602740fc55458b462702aa1d0c91a9a117c87a53198d7a4c62aa0c5e70e124aa4008553f849e0b62a9ec25506e954ee3288472aa7301d4089553787f61cf2a9ac49d0a5e1302a99d37d0af154c62c5944f29b9536e2cd94daaa1f166ca87552f828e0cfaa96c3b7076652ce12894b2aa5701fc08a552980be149aa93c613048154462cd9510aa4b094413b42dd8722095413b42d985ba0efc16c552382924ccaa79c3f329e521062bf876d1081548614182a2aa3f12743fb551d849e0dd2a8dd277095954660a484e6aa2f1044127937905ad54562468756aa2716548d55511828e543e1fd8426aa1b16ac2a285d2a9df164ca77550b881a0b5aa84c28305c621e2a83c6ef064554163a18434aa0704e4a80c4a9024953fe20691cea9fb0fbc8fa54fb87de1d4421954f98baa157c29054f785ca0a0c33280a7054553d6902920106e1534ea698888a9e7051c100549b824e526aa78c40d23995076305941d0cfd53be3a891f4a9db162c39754eb8dc612b2a74c36100c24842218c3e908610e7e1cf835083f70c4c0fd545d8b225172a73c1270401539612782d6a9c71d3c21a54e18c26183c3a054df85060b9415154dd8cd2162c39854db87f647d2a6cc58b1081520e33992572905535e1fd8204a9ab16ac2eb54d390521302a68c25b258d533e33a866f0bd54eee20593baa99b0f84377872ca99708bc1828338a9630fe4a5854c581665312a64c22f0671531e319864aa98b02b400854c3845e09daa60c303067952fe12a836ea97b46b439754bb8b2a45f42138031015e04e400851e787c2479c39654b18b2652c2a5cc611088152de2ca8426a95b0fdca5654b5894a0492a59c0dd05a920b63d3882ca9631d34a4654af8e9a12342ec54ad8b2a5132a55c39900ee0782a54c3e70b1e196c39754a7828e0cf2a52c7330569528e117833aa9430faca38549f8942147aa4ec0b523d1526e375833ca93302d410054978bb252562468adea92716ac2a285d4a9230174008548f89261762a46c67723e9522e41d85b6a43b487424454898b5a4682a43c3ef28e1519620a9464a90b18ec2285483a4ee1c22a40c39923a108562d481750892487c10a547f825a07daa3ec5e50c95479e8f38322a8f70e4c21a54798572025432b8472a8ef0f1415a5475877e0ad2a39c155084d51c62068432a8df132c2bc546d8b2a4e62a35c56709c951a617e8794a8bb16aca2e546787ba1614053813303f5519606f9176a8c7151ca30c5910ba9517e1cc8434a8bb15042ea545b81be0b6aa2cd44b0379515e40987a2a8ab18ec9a45453902a2232a28c4730af1513e445881308fd513605a8206a8971e7c3cc5449871a10b2a23c2b3288b0a2433d544389d21394a20c0392535508e01b9422a30b102c1c39184a87f0e3421a543d89ba1a12a1dc66915b950e612782d4a86f16548f854358b2a081aa19c06308a53ba6205838f086134261098ce58202337e3c487ae809f3ba46728051009e337a672cee91a1201346724ee9808601140238ee8a86318049f0542f838a4b12922d3ed062e4912a16c6050c0e43a2a15c04101ee01c29e1c119039200c49e15429806205840f581ff0af1467602d919ca84f18ac124542582360c3a9dec05d277948a626e9228a84704740ac542180be4db23fcc7710ff1507e30a932ca83b17a4384541b87da10b2a0cc0630a41089618a8224a82f1b0453154158bfe0c7403887b70455) (q (ReplayFast.packedGroup 6 0x315a45fd171114922ae0f688ab117e034c5ad4b89a8162ca65ce82f6826f0b0c9a393028007000c09b4aef80422edc59480f501f22d6c0298af0815310b44594021978e02a41dc83cb0042563c01682b317124c645aa8bb707822ca45ea8aef05b60b5c606826d0f012bbe0168bb1052e56345ad80f5058a2bba5c4c0a90c06177c054802116aa11543c04b2797122c9c22e846718dd2e266278c5b08c2315a593cb2718e52d563068b43805e11023c0c781177d2c9e22d8c9696472f8c20d8bba96132dc41608c1495df01ec45847df83de07c4017801080430f2c1e081f103da2c245918c6b16aa323c01082d701de120c5b5402196122c345918c6b008e2bbc5db8b891686008464481ef03e22eac79d829704d61f7c008803908be314a3efcc43171a2c9c112c7df04492eae584802104ce32225aacb09004232245aa80a895df07bc0f88aef247e2c625b4c39704ed2d5630186b924f12cbe1598680964748bc5914b27971a06d46214b23961200846444b0980422c245e74b2183de07ac01b833103aa0562584c3b907962c2415981ef03e2488a58cc01500362ce246bcbbf08be2f0a461c3b9078210b2459c8c3162222cc17288d696230b8417488b6918722c446182ef117d2c2605486c7160b180ca3e867e95eb1a6c1244aef803200545974aed806e55b2572c62d0d25008605483cb03de0ee40f8802115ca2bb491f82b317d92bb69b68aed08d611945fd4aed961211745824ae5961a0ee41e581f103de1d9491f82b300422edc0f6846d08ca2e246428b431b623cec63582972816508496d87b50f7a043c5b5850f0efa22a4042804117564f24a154765961a11ac6294021976e02a40108ae508da11ac2328765168e2cbc59c8b3f00321834a20843d181a2c8c26c8b6916422d540209415034e06a459347658aee190c5d345778aee15b42b2857327061d9463c4ae580422edc5728b1915ea1d96354861b0bea5644a054021976e07bc0f8923f0eca2b9458c8b050d52186c22e846716122c446068ae903e207bc008803715da021491f8b05004217cc9188aef0092045c9b886448ecb07c40f7923f176e11b4235846518ae2ce4627801501f2004401b8b87181a2d94042804124622e8c1e381170ec930361e583c103e207b4077922506852ff631b869297f74db46274bed8c1a4c625d3d21504f52d3e26c843c964f2d3c5934b8981f22d0a5b4c0f701f22c825a9c64f251d2d3e0f781ed0a1e0672599c23b056525362f28682913f180c363864a90c71a8432247df8f6e01c2054cbb701522f4a1e3c043035201c2054c3b907960ae4ac787df01522bc41e3802f08ee2efa3c0cbc308ba2f3a1e3cae5005e00b40158b39169e1e045a58b5316462cbc59c83b90aca0f1c2b98b55068213b44314781a6da117459f40a996521f7cac7889f129a011c054846516e2566c15f82d3182a18ac12487c108be48cc62d92bf00762fea054c04701f20a6c009808508ca11dc62d803b00722fec5c892bf0f6a1ee43de875f0f021df4054812900e12536009936d01f20a6c63986af129a1de43e087db05ee0afc61d80391712566c5b49339285630340d481b50c7209845d38361187d25362bb81ef0ada15942b981f124664afc9c1923f1875227e07c829b0fbe563c00983b907960ae40f583c71666088c2fd93e10f6a1ef43be8c1918be227c023807108be314c649803906822e3418e894d013604a43af489f8bf64f843de877d0f6a03e414d806900260ee41e582b917fa01c444f8bed021d227e00981eb113e565404d80390ebe04a45c64bfd80822ff262fcb330fbe563c91786c107723064316829b07960ae462f845f08c6318c5318c5698c71b043168c6914c6318a634c6c10aca0ee43a0862d2402298c634924f8b9e123a900c6b10e56287a62fca63187711dc6274c1980262d4c01c85fb27c21ef43be925509b22df45c68c85036e50ac2318bfd96d62fb6a108c6a96fb18b4a0b4b538c0a18b45a94b338fbe18b40f781f1166648fc3048b53ab2a1b043254b338c5a11dc5f894171e75218e25d831d13cd1f7e1e583c110c60b6c15f958f03e207b43ef8b7d00262ccc3528b5315ca00bc0168b39169e2cbc2fc82f704522e7691987da96a71a9414d82f70fb648cc23b92bf16a600ec0178af496a72c140168bf096672d4c58c802f17d91f7e1e583c110c60b5c16d82bf2b1e004c3ef8b4f166617ec11487b90fba2e7417b869f0d5e1a94653863327d231e422f8a6318bd2e761e583c12b160b6a3efc3cb0782218c16b82db2b1e07c40f687df16fb03c407347df806e07c40f7923f057e004c0f68b7d17fa1a945ce829b05ee1f7c3be847700e22e1c0d381a9036a2e8c61d8c0186c24bc25cecb3908be2e725fecc5f04ce11ac6534b7d83e207bc91f8b7c97db11dc62f4b7d808e2df45cecb37167d2df623b8c4f166f18fc1a14b33802615dc2b685650ae62d3c5978c0101f21a9459982f70fbe1df423b8bf100722df45ce8071008e2cda5cec1ef03da069c0da81a917da2e741b0819a90c72ff44318bb097eb168caa54b3786864e0a599c63f0c662fd42328bfa90c7218c5fe8bd5169e1a9495f87b90fba56240f881ed01de2d6a431cc1907720f2c15c958f17fa2f545a785650ada15dc2b9886300262cbc57285fb04521ed434c8b371666) (ReplayFast.packedGroup 6 0x8ec95155dba336022cad8481f903e2012aecc7030679575e09f8151002157561e282d6aba7470421155d1a31a108a95dc3f32575566e2c586692b35573ea008280926355bc10e48ff926205d447f55cd878a0edc19d55cb81c20042544c13b002126c610e91b90341247e48f8a8902da26c2ae4c3070dd1571e1828010ab8b094407182d88ee71dcc40255c3884e570410352cf80664b3aae0c031017956fe103842700624ad243cc2ed10f156f6117827aa4e749cc7b055bb860e0f42adcc175041956de2f185df0e395376a6e8340ab6b217c3dc55a187e25682ad9c28701d156c610e919b00b603a2ad7d18d083956b601a8444ab57003c0d055a98dc617aaad3c4951f61569606585a90425568e11d82b6ab430ad4192c32507a1567e0aa8208ab3b0b9c92352018b324802acdc0a108fd565625184e4a99b19a4a66559381420402ac6c3ff2385562e4038420ab0f169c109558582d6083243cc3db29b221e444783a7100e108aabfc41307a155ee1178bcf067155d60b281dcaadb0a2432c531d87e64c72a9cc1750b4e084235bc6610d6e53b633094ecaa6f0a2c5f855198b1e551aa77d4910d9953a611b85eaa9bb0f1415d54cd81420a8aa5dc8150fa1529e0a383f30411528e1f98426847b0fc411e949b850a0ad2a48c68f0d2217aa10ac40704295056011941498c70114631547f83d655d2a3bc3db2af551ce1f1957ea89b184421e4b218bfe2c82588c2e716210b7603b82dca8731284a8c542f81ba54e2a16c5a72b0d0f1e00b83c6a84f0fcca53541787be51fa984c3f1294507a60259308811307a404447f183561fc2946c3e325192e9e1f38ba6a81f0144a1354038c0650b29efc58729994f260e394e8a7070154a17537187ca53729a3c3f728994c762cc9472a62f103c8bb483d83da20f25c8c3ed04092dae3078b9086570cac5b5530787de53ba969c59b2a6d4b2601d92d2a543103caab52918afe16f2946c58d2b0949e62c6935f2b0948fe2d685470ba948962c684212382561290ad237236a0aca901c2072ae202f2900c427040e022c90551fb84aa014c13d517182a60822709c3e70b1e1e7c8c981f7293646926d8c587025e0f9c0fb4c9787ea053c37f833c9927093c9634c8f87ae0bb420e43b18b1a0ec2644d05b03623bca642c63b0a26115a639c3f7297531ae62d85eb0e4a0c1c8d94c69816a53ca62dc2530d22478a629c16b0b7d313e2cf85830b7510de21b821098770efc619c3b30569308e1098cdf020500761f982048007021400e8002983f169c0b68210982b14cc2aa4c098e9e47ea5f8c4112871156e2c2855a97db060c209836e979f0f141da8bb7845e0ad25d6c2d705b6022ca484bab87e251dc19d4ba78b1e07e25d1c4f31c250ec604f81f8868f08bc14042c987fe0b84141841d07620d1c1644b9180660ac4120468d8c9a1a325c6c5a9243e083a5c3d2c904392dc601881fd263a4c425b5c11b281d2d9602a8119038a06825b1c16d02de26d25b0c1ef03e22c225a7c50d0e352cfe30593169647173c3aa4b21863a08aa46bc60d169d22869838454912b016c077478180a631a23b2c075002102a659180a900b22c822bbc08103ae09e2054c57715e202a45e98b550f0102a65e986031142531c4508bd30c0649e4450857707960f0416b88d7112a2c8c0298b610eca02a403a8aef07960ee44588273056502a657783b907820a4c03a827501511d9644a800516462cfc03a8c8f07960f0416b8764967f042c9504b238aee2bc2586c0270c0208a244ac57717a60084ac78029112a2c3246bcafd11ae2c8601080292b1d235e6118c3300a62c82450cbd30d8e15dc45088d69643120c5b148d7804207bc0f88b0d115700a400848a197a61b1c2bb800511424a8403a8b0c91432f4c2bb8aef15e20f0402b83cb00a60b5436283b900ea09d421788ab16462eda3b2c1ed01d62dac2418c6a8aef2f4c3b285772536235a44fc05f002115de5e38bd310aa15da3b2c76517a6227c2bb4895800a00843018894913f001401080350c06228444ac6c7113e179433f80b311292286629845f18d522563638492912718049ef485790ae225409788a090af04cc098889290ab18c444f4765800a48bc2bbc06917a615dc8da8857179e11942358765189e21540028033174d21565e981eb03e230ec95080c11812041c14982b10c422d945f8885500321a6c9294b09806600423e3c293018115de3e38577161231cc2359237189d2c26010800516122f4a58cc62b10a915de3e38bd3252200840028bab161231cc59f846b18d6313c5f685769613119422f929b18b51f1e010806900ca09ec010805f00ca018c01f8aef00d209fc91b87c710af307c2358c2c8f8f48dc58c8b71161211ac5c68c0917462c8442b8b870f8e1df41e34b0996e22c645a58bad182a2c2462d808508d22e425b8cb7108d62d925c8c0d5192e1ddc59083c7172131e63a292030e5d31be0c581dc98d3041401047918bfe0c743c84c63858206bc1a4942b251a091262fc611169d315e34d8228988700d49504c3f87960ee40f581f1017602fc01982b4987707bc0f8806500211e0e0f580be81ab1e0c34c824501aa05c43af4c198a8a11425fdc0f101d52f5600280ee978701740774bbb8b1e0f9c3974bb1a31a10825d5cc2d08ca308a5c6c46b08da)))) (q (q (ReplayFast.packedGroup 6 0xda61b4975eaecf365467680f31c355a460039690aecb072c10e5763800e001407355a9ab5215e2bb0c40319c95d7e08f975aaebb0e5c11a807d04ed5d6e372830eae9f543c09c974f2ab55b660be96d8aeb30f6c1be93df2eaf46b44424431872610c2baac18900a60782ba9c5af12615b7e0b596dead4706f4b51820ca2e316641fb80b722e15d4604c91e8ad7b0bf4b5e5001858e4002191c3d506455d3eab895caae9b0f6c397574b8bfe08a2ba4cd151a2e11846885747ad6258e2ba2c4a9024a0f242bc54e38732538aba1c28307ba1da2ba0c06903811cc61f08730ae7f0dfc191573d800e003c0af573b8b6215e2b9cc0ed0c815cdea87957102bd5cd61fd93a8ae670fb4b724ad5a3b24daa50dc3ed2751285e50b8a1b0cca2b5250bc6610cd2285ab98c747231d5cbe13182b2ac1f583cad255af86fa56bab96c3f907a12fb6127839117d95cae0908578ae5308cc15b57278d4e3d92b1ec6492c795c96159864f0c1e19eab5ec3df2d795c8e7b38f690d423d92b5ed6bd2d995c86007800d01d15c7e32d82b6a8d31014a3446e18dc21c128f6d1ed282d5b161f396c4ae3b0f7cb6691ed2a0d5c6e37384a9061d5c663a194a0ae2f049c18f571586160dc2b89c6cd04ce0b62b88c24f2e1f10448f1570d89561ba2b85c2f30a015c2671880f71a055c1e392830d07a15c16007800901755c0e00780baae031bbc2c3813123cd51262059448aba70f64ae956ff87c253b2b7ed6cd23ae4f7ab7dc3832896505ab5ec1332d795be601480baa39f103c8e7437386120dcab7bc40f2deb0fac21956f38d32503ab78c16d037d1e2e3c58424addf12546ce56ed99ca04041d387850f0e20643e684890d460a8ab75c0cb28595ba62069448adcf1b7438c56e588160e3421753118c6217aa190c6eb0641065e2098196817300c405c9310adc71b74aaf8718adc3103c604537f80a24dfca0756dbadb62fc2b6fc4070fda462c1a8820d0486031416a56dd85ae0e44b6dc3c519255a1eb4387a0adb30c2464956d7894a128c18756d5818a2fc2b69c25b05a90d9e1b382d4ada30c241e8432184460c82b67c609056d541e0999506ad9b0f7c2c4813303ed5b2e3ff96c987fe1082b60c3e70b1e1e7c8c996c0ad8f00ac0ac56c5ac8e475ca765539880e54e2b61c5df0e095b065d391d50e5d5afe206842ead7b47b419156bba62a4a32b5cc40d18110a861eb82a0ad6f0f5c15156b5800a056ab59c2db05ae017494e56b18016001405e56af87ea1bfc2cb8740ac4f10542194937ac4e24dab56d1c1191d5aae9088426ad530fa494a56a784e60cfab52c60b0d05464616b82d9051646424e3c16f02d6271ab51c79b0f594b6603082d8854b4b6415256a180a64a72b4fc25305b14c4e3939312859b0b34963569dace20b620c9c193031a0042b4dc06105a95a6620395a4ad2f12840d055bb8e4a56eab4ac03100660cfab06c0312c195a4e0038080ad2300140745665acca4b4ab47c4a90af15a361f981512c195a2e1eb8422ad131eb4b43c79b037d5a168c98786ad071bac0939534ad030ce4309833ca97f104ca5f557f860655faa74c1bf024e543a95dc15525760cfc18394e8acff10ec23c567d84f20a0402b8260acf700ac0ad5679abc20a8ab05c14b2c1559de02d819aaceb103c8cd41978b5e065c11056738c761c62b38c63d0e3159beaf0829eacdb103c8e65173813a45cab35c165037d59a60668100accf12a428f5665866a543ab31c58d08fd59863ae883eacbf0f64b03944ba382108221bc49d0b4e10da0e1d44b038559662c49658acbb166ca8783350e81596e2c483d92cb304bc0fb565780a6015c16a54d1830e5342194c3c506520ad2b2ac3f1066e0ac410455a18e460fc4ad082b50aca0ccc3a05653888a500401a82b2aca30fc411d9628ac9f0fc411d962eac9b16bc0ca82208dfb0fc437e86790e75592e04f81f4ac9315a40578096ac8f0f9c1d851b187ce46c2b22c45d1a793bfe181836e9d433a840d48efeac87087402d919aac830fc40a880b7040156cead982b29e8f3d1c70d82c71ed158fe02a819aac7b191c2f5563b878a0acab1cc029010158de317871881cb001c0725173974e45cc07d56359f6a3edc3508fb2a8b30f9ca2c91b0ac670fc411d8151067158c602a81a0ac5f00a4159562d881e461ab15c02b067d52fe0c994bea36710548d9423d8cea08f2b14c0b70565589e29d8abaab3f1664acf562588220a141f8822f0712093c15a91e30d7209e2b11c3ff07021082611c0cb0b52308a438c8710de5588618281190671587e1e28340ac3b1d647b7561b87b61cb2b0cd2b317cd585e3ae8f80ac2b06140ee5613845e0adab08c65b05453396ad280cb19c9574eae983b0ac1f4c541d8560d846a0ce2b05c235067d58267bd8f35053a365a8bac09f22e9581e1ec83b095eb013457a5605806a139ab01c05300b6076ab00c4032b4957fe9808522abfb1e7c17687ff084557ee12e91e2abf3475c5d355f7828e5322afac57b235557ce393828907a14dd60c09374abdb0b9caf655f182f652d25d5c22f0cb61bac5d555ef845e09e2af6c0eb1c3557ae2a184a125c957a62c7872eabcf102410955e583de0c148d951a58b1e0f9c8d281f6ab97038cae555e3a9b2514cacd51a5a3ae4692af0c7cf0f45577e9aa827cabbb) (q (ReplayFast.packedGroup 6 0x2fc6ca86c10d7a1b0c34f8d731b7e00bc2208d750bda37b46e0861f1af135d69b78dbf246e17bc6ba8da91fca35e26dfcd9b08ba36626bac5ef26de0a646ba8dbd0c4235e26bac61f08ba11846ba8d989af7002c2394d759aea36fc6bcc85d267135d601785c327ca086c45c80cb133535ce6bb8d7b1afe11742308d751af248dc62f85c91ae61ce46be82991c0137c69b7848d017e365435e86c304ca37fc23084671be237b46d78ddd053200bc220843f0c2216446f787391c031cac5114dff84ca366c22e98591bfa38046f0802f088210fc30885910e7237fc3958a2330b70a646d95859b0b200bc6cc585980ae02042a3843f1b312d2e01780810a8e10fa59cc48d017e1b04c2a8b38969302fc6d04b39891a02fc3608d9b0c6e4db4228800b000a16ac92c8b39169a2d2c5a38dfb08d261646f14b478b924ffa59cc46b08da2d1c2e48541087e2cf459c93fe968f16ac6f08b49168e616621f844109c2615e3089198b0ab11946d04b8786c22e1a63cc66118f1614e332866911d561461f68200b09f18b431c827a86cf0f141b3584d825e5a1cb2c584b8806168c930584981965e12c23c5ad081e087228cc519290961160788492b087014416193030f7f1efc17a584180a60202c1fc317219d08b6013822cb07b343c22d8d10b0770fb4bb54a078cd2281ac1cc5ab293d24d62b385d0925724ac29b8934ad6b0034b5a583783ea60d640e85b8b067159c2ea55358afa167ca9a93610b715d4e2079752b06305ac203832cb05f1d4439e557d8b2a08228ccc5910a8246629a6d57d0cf61c9c9a6582da82e4c5460f582b85de5a2ac14c3db05de198ca5e968a90d321a4424582786fa107ac12c63108a1534e9ef86ef29a55a56b4a982388d6119481d564b8b1a592a606d4211819280e1ec8a02ab73101cadc56d987225b62b05c3972c1557c609e95f0a47f164491f4b2180462c82ab9c3df2ae55c36186970cb0430f2c054865b07720ae23ebc0191e750b263eb82c8aa83177caa040d58092035293cc3e324f131e62c08c78a9eb018ca7a544b87b2512ab83c1ef2e0d607e20083ff147521de29e8876b03b0f94396581b801e056ac0cc3e303f1280e1f18a02b02f002c00280c0a897512c0fc494f8276253aad6c6072b5960562d1859f1395604e81e98119a26117c826580f89b20cf2bbfc0c92efd60368eb94d8b017100c60f51899c262e9c1e29188abcf0324af35809944e591c4aa5807882e0f42c02c06308ad600eaa485bcaf4718fc2f55767aece5e8c66180f91ae1600627484e70e024cb2bffc53d12815ec6bd88e22851f0a3c32c5695a082117c82854dda9ba10fa6acd0d51a625a546ac57fd80c6086abfdcd171a1e117468857f98ade158427457f787ea1d02bfac2e314095fce17382ed13c55fc623b8f5cafdf0ef41d9833aafdb1554bf5c76f08495fa6007800901795f9e23b8d9cafcb04740ad55dd87e20ad4aee82b8afc7166c3a04a0387ce280aacfc3f32b3d4e7e252939eafc312940d246f9860e1be2befc46b218d55fe0f6957ea44b0f8c91257dd8cee5ababedd5d7084d56d6ada866aafb30ad401980baafaf02649eac3d903f143569ea90d508be4402b4ac45d1a7d4f56232846b2171255eb4a92b4929f12a49ea494b92ae253c173894a92af0bb41718956afab062c77f57d385320a5c6fb57d1a46e10f492f8611067d5f3e2cd91e90116480a341c64704c1149630585250d055efebdf843eaf9b181c221565d87ea597254ec5810afa2a72be5c3d907ae2542be4c977013e236abe3c53914915f1645e88c905c2236aa6ec03b29b90ca61f88328af872b3c2958ac4af830fd4ab28740af7f0fcc0a8803504015e66bcc8f60af7b0fccae395d706795eee27384e90e021102bdcd3550a395ede1ff9196928b027c4a257b58b461dd410757b3846a00f29cfc305273d4f5618293d4929b177c4a6546fa46e51babd8cf6101ee33d294fc70106751be637c929ea8df139c19b84e489ab1354a37497f8b02160c2be897eaf5f28049468972951300c454457ad8f3e4a32bd5d0f3224a11946a557a98c1a56b2bd3c3bd07660d02bd2c02b06815e8e07b80f519695e8661f8020af3f0f641eb83db12a55e6e711979b1b395e760e881cb27615e6e0798cf4aa934834108432d8b4655241084325865a0c92a6ec3f1006a00e4a6e577baef624cc295892caf33367407c8cf4af2f0f141db8340aefb5df4551579588ae5e4e2f384acaf2300d415b578fa8020d02bc6c05b00ba3bfabc5d5c707a15e2602c8112abdf0e5caf74f55858a0b047aa53bf8b664efabc3c5e70bbe1c0a480c9010a72270a5b4c22f16d13f666e7829d1fb15e162d184032f0716f49068212af03022c01480bcaeff10245fa577d8a562a6ab40c55f0249552e2d184032a95576619e86dd2d02576274fcef51a2a06a474f577b8a665de629c8ab69913322468957778a662a8aad5c00b2b5554c633483e52a6158861179620aeeb16649a35773ad9a4c54a9c5771801a00140b051c1a51a4704b45576f80fe044ab8fc59724ce1cf2af4c3e70f3e464c5d395e901325c7a48fc149041123fe47f891eae630f6cb98576d8c261c12a1cc59928715dae2cc8206aed30e341c9830e81cb014c0728080938f016c0ce48ff938e23fab14c2312c515d7e05b81450401) (ReplayFast.packedGroup 6 0xad2b39c5c50b9615e2b22c2971ae558de34d93ecac3f04bc74655f988d65912a0fc5290b7550161f8822f2c3e46f27f2cfe523614c4618192f787e25322975d80d25194b5e1c597d4a387105410e4e1387d20c0c1c38e12a34b1e8441484be9fcb475c5dd4ef58dd6049c8d24e87abf22eea1add07109fa3bd21aac35b06a9194e327865305b537c62ef85e50cfd091e1a582c3048d01c607980709bd30fb4a384de59ec633dc07b8e249bb35a54bfd466387ca198c2c0872e9b83328c7d24d8d9b1a3b5427b8fa09b1b13d42798ee29aeb35d474384b51d2535d625c84b71f1d32c627394b909d132be2fd8dbe99473e9c2308f94993316442e94b498b262d22643c3e723862eea641c0451605319e02d929c963f4c0458f4c518e4e0f341e1869301da18e416a4c4d8c721a7231ec7250c7a0d8c38c4b238e462c8a624cb0f08be315261bc5cf0e461b2c3aa486390c62c2c603c45d160d2dbe587846518d917760788c87193a04245b78c2b18261aa40258136849b1b641a785dd0f92093230ac2c513bd10be21793010c2a2f125dec7270e4a5e8a30ac615177a2bca602c4db301d2ef6232842f04ce2f425d7c5cf085a4aca5d2c037280928de3928a36885f10bc5da4ba18e4e1a725cac7252ce510be30a842f15e528de31d850d0e2d10be51b8465246e10bc5ca8ba10d32216451b862108d635d46108c51163e318435486449743011451b846b08ca48dc6108c5126062c7c6304b958e4a1c8c199976c963f1c9c1e683c30c6e508416a869c96071a9409b4a37885e09c45e8442f885e185413f442f963e2c0c30a8baf0c8e18bc31683c907860dc43048c47174250042178c07190110be1e483c306e20eec2318a37085e2e94624934509b20cf45ca8bbd180a2e046268c1a972b30dc5ca8cb1189b106c18c8a60989332845de8c12974b00ec1e683bb0792328c9a284d925364fec19e82b925912e861e483c306e22e845de8ba4963f319c5818615162a18245d48af916020f341e183c90c5e18b41b88b1f05ae616458d4c478e4e1c949884c1d8c6209fa581cb03187a37646338c470c8e18b460e8c49146e31343558ade960718545818c8308be3102641c7270e4a319c62386092621319e30a864304fd1c0e26c870290c711942358c508bdf17bc4314c35993211945894c07879a0f0c16b8c25181e616463e4bbd86962a525d7c60917531c9c39285ea974b2c7c640845f18cd2e8657c8c0f08be302a51bc3bb07861c8c21687568eb71c94b1b461584ca09bc6f48a370c2a51543ad4b9f986a321a3adc75b07920f0c1b7856b0ae22e0e28f871a8fe331142308c408eb74bdc3ad8dd928024bec26d8b831882303c3f88ba897074bdc3ad84db25f637c431a8dc107920f0c1b7871b09e246642a18b9f180a30745c192eb17412e7e6e08723173e1a6442c86450d3e1d546574b9f87760f2419e8baf174a2e7c5c08c1b03560c6448d4baf980e31246f29302974b01444268ba126062eba3adc3c907860dbc3ad845d174a302c61e83491842302c1e687250786474c16b983318c11d6e6e083c907860dbc6208c25181e2ea462893570be61a6442c86450e4a1aa48e98c7c8c2b28dc6f4826f04ca0eec1e18723177a37046c68615305e3f946208c25181e2ea462893570be61a6442c86450d3e1acc64185cf085a1d6a7f2c45d17811fc663f87f1171536362b585710a4e37041e483c306de38047f28c711882303c5d48c81069213dc5454bbd946e15ac2b88bbd187314849c54c3588ce31525decbc900b228dc6f48265005a0f342ba856b07860f242b8936d05ae2ef499b8125043a00440758097283e2ee45ef8d8d17b22f0430e86990d5217cc96b4bbd80b24db413283c9078609bc51b836f1bd200b41e685750ae201fc084810b012e004409284550c32177c3fa8bbd0d3e12342778d750c8a216434c8d8c977b0eec1e1842d0e461d5c5de985d195e30d43538c38b0bb24e46ffca8f07022aaa51bcdff246237fc90280551bd209bc1328615146e1a7cc2f8c130c424db4c2e585f88ce2f0251bd85f08ce4db451b585f87920f0c1b88c1318563114650834b151e1aa49b78c9c946f0f341e182d707920dc46338c0b187a3084630834b0d520b0c51b585d982630ac6228ca1193a31641a582c30be621741235859869660ce1618a389bff37fc6f44bcd979a2f12c17cc6d08ba315230ac02d0c2a11027f2c461182630ac6228ca11b76014494b85ef0d5e2172700ce0108ba118462c4e0198e2119c6284bcd88c22f326ffcbc508ba48dc5e04df18bde17c46ba8cab96aa32aa657c6b30d5232ba6f4c27317a137966208051180d37862ef87169bbb18d434e4dd98e4e1c9430a85ea9b83187c3108c0e9b7b2d5463a4dbb96aa326a6c6cbb517724ce45af4d758be617c46324d738c5607a45a5c69b16192d261f7982e96731b0459c848d16912ce659c848d017e32d424680bf0d821af4361869f26de37c46b98053169635d46c68dbd08ba36ea6c6cda91b1a366a5cecb0d173a0bd26c6c6210bde117442e8d8c9b7f0a641144d8d8c42014ca0782bf01d2001c04093e503ae36349978dd89b5336a422e84611bc136a66ee84671bd12d2e91b802f088210fc5a580810c22164413c81d1306613a26bacded08ba11846f28b4b1bf935ce6f8936f091a))) (q (ReplayFast.packedGroup 6 0x1c0c36186c9163a2c6c5878b168c7b2f9c30a930104d218f4217886308da11946388bf719022c8c38185f50c3a1b0c3648c7f18fa31d4587c6d90bde19348bf47038e4a1c8c3088702946f5d0c3ff4615977228dc587802f253628dc5878ae5079a15ac1e1861500ae01540298c1104420b5403a8b6d05822d1445880cb1325185634b8c8b0d2e28dc5728b0f17e609a4598802f085e15dc6088615079a0f0c2fa8b2505aa2db41608b4513c12c9607892fb005e1c9c082875b088210fc2ef84db164a1ee43ee8ba1057e4dcc17b4b25a7c2089c5ab831d164918561e683c30d9e0b5c6458615173e04145b74b319b82322c1348bb504d200bc57283cd07862cc416a936d0c2b1b3c5cf861496e715d42b585630ae20b045b94615968a324430a8b6c96630f341e194210d9e0b5c5988b6f173f1abc6464b318ad60f0c0828b3096df1d6c4ef82c319212c3e34b8b0f16de322a5a8c42f15ee0a6458b4b0f8d2e2c3a5a2d8dd19192cbe980827a961f4c045e2475b885e2c3c3ad8bfe961f0a6414b8b5095cb10bc1e683bb056646d4b4a4a378d2e2f445728be7085e3cec5978c910d52186c62a8601004e0f0c1e4982f173e11ac51b8b0f00b2075c613940b04562d141888029010203c4082826916da30449c593cd0a1e10649f94c27885e3cec3009590965f315435d8b2f08d62c3a597cc27085e0f341dd8723165d309e6138c5100520f242b8810501165e740404c2780a631425f9c42f17652f16217827a96630204bb292b695cb2f046468b3115ca18743108c950c7a3042598c69719152b9621783cd07760ad42358f3b31ba2c3c01392530f6a1a6423b8b4525ea2db40f4826918211a5e13586968eb70a6c598469797ce10bc39383cd07760f0c3ad86310d2e2f143658c3727d2298c32582df04ea180c15a8bb918922fcc2348c9d17f2304c64d8de5008a2b925f9c42f18162fcc6308c2718b931262178af915ee2c6c58b8c2785861a9414c89de8d2f18c4a1086bf0d2d2f162178727079a0eec1e1872318920b5c15a8c27192210bc79d8c11191a0a6416186a513be19246234ae585322c0a3adcbe70eb630dc5e4475b97ce1c9c5728be70eb62f1413a856b079a648c1e182d70ae21474c8f84493241648e58d846319396486526868b1595647e39387252c79312630186c50cf52b9635f8ae48eb715ac2b8875b323e0d9428f8bc5186e18bc393872504ea312430385eab23f1c94c8ec62f0e2d646e3088bbcb233042cb1c4b8981ea2e22c8bc34f151564560158055038a0202c89c11d23720ecc21358bf870662fabc6c4a10a821392b69c12f03e9488e15c82b50116488ab06c411050a0c0c3fd95e503e26084b0680112f1a5b4ac88c3c5076e0ce25c4c2971711643e3918756a4cb02c4932590d9da233bc0d48e84afe35fc46ca590b8c1e2d4a5b0cb6100414bbe00492eeb2131b74b8a590783c60d5c0ed5905a24e37cc23b90c6b20713f47cb590185da5a2a180c3010f2963fe06f955a902320a440857ed85e65fb2c73cfab31ce3e52c7ec83f2fba1d72c7dc3d507061082a2dc41528b563e63548f6eb1ef158c2b585d6b1eb16cc3ae4f47818a3d1a800c4fd1ebd38fe71f9001210963ce20691e29e8f3d547a358f1816a0acac77c3eb289163b6206941ab1d714e43c658e98eaa286aa82c3992a09639e2418e22b1cb1aac7d858e38e86521ac70c29d052e417ac6fc755086563762178f3b0532309ac6dc38f236d534e2c3849d0262534ac6cc42f0565635e20d8f7ab1ab0fb4a7f58d3a13e422422e9090b1a30fa49dc547587d651d4b7a5879b0f255cac1bc539306d632e69d98cb1a91633e1f591ceaedb037cbb658cd880660aac65c45d1acd63261cc941ab18f100421157e79f0a5f9c7d458c5a50209a48e858c387c60a6c0fc58c1885e0f341dd82b49cfb06d473e410385e6040ac4ec583313962fec05918d2b2d62f61ec984cb17760d4b6658b988ca34bac5bc3811da162d6b2c812f038562ce4098848b163112424258af8a664834c0558ad813255a2c55c7492c3562a640795688edf1dbc21058a7af5a2112c52c3f923e9628e29c85b9103a5962c50d20d24d1627e2c1887cb13b16e4c4dc81d2ae5483690685b8b13349a4069921cb12f166c1fd920329b562561fc86770e7552361fc948ca40719dc901482dad9a20b426058939aea3a32c48c597311f1d3c33b94fcb11b19dca4d588b8e9e20fac44c67729b508261fd8208a7730e1c9dc588787ea0cf2c42cf8309fa3e42c41cf7319de11947bc588188be33e2c3fc395086946fe1f091bf27bd3c9e27e8f26b0fb165c2734bcf979e4c22c3dc3db2c4561e640e8554b0ef0d040ea833ab0eb20643ce58738cd251cac38c84523264f7ac1bc12f306d61be2b685d4b0db363476c435b86b6413ac35c5ab0a3d504e20794129faf414c7eb829d1b954a062069280b0d3106c7af58679ee2106c7ae58658b5a618e2ca85d4b0c34144233903ab0bf0a64586585d853235cac2cc4152aad60ce2ae8426b01f189c997580d881a471ac01d04f20d2117481f55b59f66435622e8f869bfb0a5c6fe50bba07e117c8274dbfa1aa118c2368469217517e62fc8027053256d46df4d3388b611846994d4188ce3502beacf871f2e117c67b57a38b46101cc01576d882a466ab4ac3cd085e) (q (ReplayFast.packedGroup 6 0xb8420e4cad8b5615042e84b738b4216e2104c59b04112dbe6568b7316de3bba5b9c34f16e63fe2656d03916e63bf2655c5a32bcd32a63438e3f058a0b0c71a4ca19b1a0d6a64fcc9f053a0a6c7ed4c9f9b6e0a646ea4c9d9fba40dc14b8dda992b14e4b0f488f9116223c3e788072d6e0e9c20f4c918fe25f52646c4f31f45322e1be95e92d953206065810098ff0bf4b8e4c7da7be46b4c7d4b8d8b4e05b45c64c7599aa3ad422f8eae98e3079c2d493f898db0f7cb7d4c6585323652630c75d23e931661768d9498af06cc67b4c5598a23cfc14b8f6698a30a7414d8f3298970df4b5e4b9f88220a1416d81eb07ee0f44184830b173e312605780b70021311603e823104ed310637f93d6987b18c49a74c39849e492a45dc0a1013e255245bd853116e198445d4c3785b62d4c16a4c359a6634b2619d5cb05b530c621783cd2d2a0acc5d6c6bb1759309e00580050175309620794fa97632ec41084beb801600145f54c1b8e42161c3f04c1788020b848e04c1388060b9cae895e6982310548bb448b8892122a607c57f3095302e0b685330659300e173966897ff105406f821897f304642134bf78cd22ee25f9c415171d2fbe8c69268910b0b844424beb8b5a4dd406d821a97d318148fb4bbd87da1654a1a8bbd084d2f9e8cd964324012cc62cf8b3097b3026407e4bcd8a66313a5e2c09923791dceb18800927c903ee3b980fa977b611c5b6931697730f6ca5e8422976b0f6404e95fd30312ece295849d0b724d842604bafaea255a25cfc285173d2e861429207173f0b548e4990b05652e562d6883c972762cc23c4b8f8b5a45dc8ce821c971b100c5c5d68904212e1603f81e29707462c934482d8b1204cc4164b818032011462b824a96ff0aa415783d090e74fb436c87b510e61c425b9c34d06923ffa5b7cefd06963b9a5b6c08b006246725b3d19b16af0ecc1034b518b2616b41fd8427286a55c48bb821d01164672327c63523ea193c0b14b35850a30cc8f1407180be114a020c64f0c6e17aa00ac041002a01c2598c57d0b75000e8d88003174d2c960658b8c964716ac9bb4b1f8b4655242dc42478c46091a58ec10725692c6e01a97a9088a2c4e3088740961f1944583c08f08e52b9622a89eb8bca11ca4cad22f10c700149c2461d8c3a4d4a3f8c7f119e6116c67847f188d2118c7c145f189b64922072cbe701ca17c41dd83c3175e2f223adc9d901a6265233ec02f087d17c6587867d163a2f9c072867d161e1fc4375842f0be21d6c5fc88632602190c638861f186a36ec4f5923310b619143578c2a93d731c43218c35085e2fe41138b2518551d6e3f886eb085e0f241dd833b0be211b4230930117ee1d6c5858c6d16aa31d44f58c7d0c3617bc42d9233044e0a6461249eb885e2fdc3618c2515ca0a6435789ea8fe32c1c62287f11896119c5de861118792c1e5898b07163611842338b1f16462cc459a8bbd1b7a380259ac6110c163172598ccab18c92c7e233846116622ef459a8611163e32b259acb1f18c12cc639387251c0231fc63e8611251d2c8e58d8461085e186c9808e0118fe2fdc2718b8b0bde48e493a4b1b96262c1c64f8b1b163b4c047004b1b885e2fe42fa87270e4a1844271928f0bd62e3c6dd8c9d0c3249d43509590962711b4232846b193e31c4c8d8c58960f2c4c58e846108ce2c2cc8d8b06961f19f432180e5085e09e257cc37d2d912bdea2a851e94e715ac2b88b95170527be34292cb09cd1d6e43184610eb5218e6228317193d1d6e63f831718811a5e34b86690cc227aa34bc9ef0cca29ca33ecbd117ce0f0c07283bb085a647cc87463d885e18f45f78c0306322dfa31ecb93062e0c745c245dd8c06177230ac42f0eb62fac59a829d18611776362867c81cb039434b8bd081cb1a5c217863d01ca01a413d40e581ca1a5c31e8bc517ce185458f863d177215ac2b894550bba218c0e581d71871177634f8b230bb9218e1e683c3163e0b5c4318059323210bc5da8b2d17662d7c5b98b8890c701649f345dd8d521abc64e8ca908ce2d5463040e590c62f7c5f3861510c62ee431e8b5715ee1184587845d0d2e1c9458d87190e36177c0728511186a380459285dd00aa072c017808081cb0f341e182d70ad615c410e851f1646173c34f86c92566106457c81d717b22ed4c21875b02164cb4072848316cd2c6e5f38615179a173c1c692b295f32be458d8b5130852c3e392856b0ae21b0c5918ca123a64a9c9b34af78e4a15ac2b88c8115ee1b0c8e9936716464a9a57bcb31181e0f341e18b6e90c72f9c30a8bb916ae18f41e683c310c62bdc5878b3116da1b0c5b7c2d718fa0b0c4f04b6d96622c8c7008b55143a1abc63a4b31885e2fdc391829918ea1b243404b0f8e1a2ee430a8be70ad615c42308b0f164a2c8c2e781d716612c962178bf905322c92587cbcd17ce18545ab81d7161d2d5e1dd969515ca1b245918e0096631b242a8875b0a4e0154c8c4b259b763802587c4610e1a15ac2b88b0f0a3a11245084b0f97ce18542e78b0f25660e4c4f64b0f920e2f9c2b585630ae2173c95985511432149cc3c805512a264648f84af7885e0eec1e48be9181e118422e8c131816173c0eb855315ca2d5438184db182e0d0460d8b8105320c744f6463d84d218f45794863961618742178af70bea218c2308b131646) (ReplayFast.packedGroup 6 0x3f147d7845d1f4211ac6808059323236947b680451f8a005c7c8846b1a0211747d0936f1f9e17cc354801e971301147e280171f2211ac6808faf08ba3e849b78fcf00b2119c7dd85f303ae64647b68da50d5209bc7a1801fa7c2007c14b87b91eae1f7431f9589068638ba59fd7e92e6d2cdec19821c90b74c0413f4773808a3f1431080468c8b1ccc59f46398612540230fc5e90cfd17d60e68772808b0114680861f0bea3d5a022c61f1eae01145ee80171f22006c30f8f5708be11a47d08fbb264e4fa47718f6d18c638ba30fc0171f2218cc136826704d634047a18f6d1efe006c22f84691f423eec7d7932727d23b8c71781af28561de491993ed0c3e467c7e9461f802e3e443638f6d30be3f2a2fac273008903561328f56802f005c06a8fc5058b00e49c240d5858a3eec06a846117bd0b169fe8016808b01147a140d581aa0dec3218225a46e09e206ac0171efe03547a1940109b609bc7dd846d1a0103567bf80d504d234042328bde81ab01147ab4017802e3db2023d3011ead005e11280471c5e005c74a802301aa340400f8f571f8a119459b8fa081ab007c7ab8fc5058a48cc42d8b551f961abc59b80d51f410b16a05925327823692023d2371e86007c7ab80171f8a3a5401180471f961abc657923310b6005c7e28bdf01ab17d430f8644808f48dc7a1801f1eae005c7e28e950046011c1628fcf0c720afc30691b51b4a03d4a0587bd0efa1104002802f04c2340414083c706c23b8a023c0471a0203dc6bc8fcb236a36945c480d50d5211940028fcf26da3e826bcc6af165332bc14c8b28808f007c7ab802f01aa36940238bdfa6023e8206acb890d5e4a6c7e540478c3e17d48da8fcb0d5e564465740179d2a03547178f6d008e3e849a58d01002e4fc47ab801f1e8648bc0318ee318c62f72023cf6d1d2a4fec6d28bdf1eae48dc0238f4297bf007c1124bdd84e23dfa06ac0d5044b48dc7a140d59d2a01147ab8f6d27f64fa46d28fa1008f0a5c011826d1a0203e4023826b1efe035411248d7822e1e4206ac1bb036a3eec9a28e94808b3db400fc0451a02007c7d0934b1f8a18842fa936f1f9e1aa406a8d791c5d03560228d01003e3e8406a8f91005e0d0c460c5df088103560228d0101aa38bc7d7810901aa38bc01380451a02007c7d093e926de3f1446092530f6a1a6497c8ee308ce4f747dd48c185260a5cbc08da481ab007c7d080451a020164111824301aa369401488c101e248bc7e2857708ce3eea460cfaf008a340406a8da500960b040628439003e3e8402c824326de64640858fcf05b24c0c3e09233161a0a4c05f843b118250e49c540d580960114680801f1f4250c43da869926064dbc7e74045803e3e8400c80451f22235c7e2863108d23eec91693e91dc638bc5ee80f701aa369246bc04508d63e42022c045003e3e8446b8fc517be4c0c99c8fcf284238ba5efc0190f8248cca058caf1b4a46d47e548d791ae3eba5eec01f1f422f746578fcb08d63f147d7801f10aa3e825eec2c1008a2f745ef87b50d324c0c99c82491f9e3f1430c84691f763ebc360937d08a22d1c24740d5804e0b04a18808501aa1ed246bc01f1f424fa4717934b27f65d9c6d2810d052e235c5be8fce91af012c09b869f0925007e0289689003e340422f84631f5e3e447dd93fb1b4a0a5c07c8b7d1f9e4c0c58187c11f9648cc46b93f51fa5007eb44862b00a25a547c8802708b63ebc7dd801f04ea3dfc9b187c1246632bc58693ed1f960a4c7e986c71be2467a9b1c24903d24cbc15f8e2f1dc6014c9b193e4ad2b4e1cb44cfc50c56088c121846508ba11846808faf1f223eec00f9689005e15dca0580530f6a38bc34c81e8ad133f1411182431b4a119422e84611a023e447dd801f005215dc61396b1281a16641fb84db084d007e315810b021236947178297003e07a46b987c11f2248cc9c392531f89587e0028452ac2b0fecbf155fd8c0a180c39c4b57843608642ae8b56abcf002400281a0aba307bca6298209d470a145f84ba188220a1416a825b0e460fe45d094c503de5b425d0c3f90e4610441429821249a2e82693cea30352349a0fed8e11b9902e60fe80b896ff10bc5bf4c418a863102ad7c3d5317d55262c496d2a36707b48d94d3388c634ca1b3c3bd06cd17be30d85ee995b16446564b238a822c8aa8cc5912f192e960e38ba4845b18041164c0d80be3032331c7450cc526c6b2189b098d708f463542c9900a0b22a6ed23d29b9541e1f997daa99b0f9ca8343e587ca5332a5ed31d2f7d0c962178324a8d7100cc8053f3894a139a3b7c76f0b754f9e5c18842995332a473a82c120594f5e391972c9d0f027c7434c8b87b2322a9e6c3f731e146c67a391b0a6e7041415952f9809a4c0c7e792f91f814d863598fc0a6a7100cad79538a4070fec2cd920286470df417e8322a597168493052498eba3f4291cc3f9311946c670c8e2b0586386a8d6c2e3019a627a8c6c3df076145fe19a839aa2eb12b4a285039a2ea581a7ffc4c925153fe62a296149fb71af416c4efd8b9e3dba77ace231e9e0b1c7d54ee787b216340fb4e358e8e60a2700c56530dd20b624e882c98730e2461c433b86763bd419c4ddb87fe5ab4a8c4dbd8b5a0872632cc990b2251aa62acc551b4631466288c651b2131f663e83a52e0136ee2c098aa9a5b))))) (q (q (q (ReplayFast.packedGroup 6 0x1cccae6597f961e15e2195c32b284a585430fc5e30c3d0d561aa924d29220b5ac85c40732155cee587973a9c1b094c13d4e099c1238340d48cc4b2a30034002815e9d5706a47554291801e046c1485527aa4e2dacb0a4933b2a224cacbcc0a132f12d4620a8b50b2fb049c191447d8afe14dc21d85b9316611f2cbdc3d907aa2582cbcc66508fd65de1eb857f0142199423f8817100e1f4ccb983a7305565d69288fbcb2e7028433282a2b2e31d747d856338cf219c42f554bf871208bc181957f322252fcb198287027e0042cb7c5a1019a65b63458488b2d746ec16b54e588225392c25c75328bd59260758e2c966f105414283f72ebe2cdcc2595cb26ea59248cd4b3782f604e459b5969813e1e8c3c48c02b2cf0f7c0fc5965903a581acb1c0550349658601781e2b2bf309c94e595d8a8e3262cadc3b32bb5656621d847aae03124cb8059578e8637a2bafc3f72ebd6556a758578a3e716042de91f329b146263cf9188b2a7051405b9850b2a30e0c536594f87fe2a32926c72524992fce11791809393100c4e4485f8b2a2fca411c85f10451d7e3af87b48597033434582ca94cf0ed4649473187d65b92280c12d025e299a1d0c5870dde1cc2165c66105d6140435a83a1073a0b2aca6c1b11dc9652ea06925f22d565267c999478b9e3e1aca2c58f282d650e2008a4c98670a141fb841503da08f4add965129220b6c61980e301c257942b1950698d757943fd81a08cdf0fc4635822f0cde526aca0d5bb0e2d64fe1f08c7897bf0f6c5ef58df87da1034c6f593daef615347b1593b882a304410e817b2b9564e620993af011645dac9bd50f16da47a2a29c66929b2514cab45935a99e2c22c99c40b071a506ac47c59b311d64c6b328434b13316a4345989886770fc41178303067564be11795e8b25b0ba42009260b257524416d5929a326131a5d5c37b1755649ea4896b29777163c3ce888331862eeac92c7531bd1648e3a894a0b237629c948448189021e8a1c3c3872d51644e1ec81750b4e2ec2c87c65123e9642e0b596a2a18713dc86159018b5e55bc11058f1a4ca47a2c70c6050c065852b40c2050766555ab01c035255557c61029523076a0ecc05880ab2be122ae04581db2c0622aa7a1cf432ab2051409c82bca6a316bc250859903d6086c8cd8b672ade0f0c9a8549987ee52627a1c1852aae55647a183bd0766036c213968124c9627e2d782bd0436627c5b358ddb16616dac5fc4a10b321bfcb5781552b3e46d427658ab8b5e504c20791e92a1e2db410e589f815655bac46c5a11081621e1ff876eaeaf53641709756a72712a40c7813f272561be2d08486b0bf05f40c39264abe357c415e937504312d5e5ab82bd81b60af2c29d55b2aaa0af2c25c4152b960862c19d5550826166410c919b031a15a493293a3305d555606d95548e9316043a485bab05f482c999582987da103c5f3444587f6166c58d82090072138c222860d2c29204623d8811097d5fbe91e8c5f0e715f8e2c987510ba91dce2d58772afb703942bc57d588a2114c2ef800508815f4e2209518af9f018c22a57bfa4be5034abe579d8a3e5e3631d834297e70fdc8be80af084e02dc5f957818b265e029ecc43f087a00149ec57818e9a1752bb5c1eb084e081c9be86f0aecb17842395743805e5cc602c8080897b11e440884bcae5b001c220561fac3e10fa9afc3d907064d7ca0b571d85e6574a240c8130901209641284bcae07209c25f56f58ea65bd2b80c5ad0b2a175ab7dc65b2c294fde9fb847a8aaf0f64b0744c78cc22eea261c4c30aae131ab69c0cd0196268ab68c34f17015b2e56c96bd95665ab63a48ae2ad2b16843b754c187125302750cea11a412c2614283b506120ad458491c8ab235644872968988be444aac8c46b08ca4312ac6c303310d562640e918c9ef30fdc05a91c89ee33dc47bc845d1ee550c61ed958d2c354fd69fa837f070229829fac91b06fa249a9f8c5930e814f86bf78efea74749949d1809683fb5f4c0fe53dd827249929e0c0312e06056a9d7c5ad032608729b1c6c723c14d4e0c1955b03b2035c06d920897bf1d245ef532f83d6644c2bc532385ce4982987c3fb2f9d4be632d874329b521f62c6887ca5bb0b8c141959b29760f92780c4f709e63c0293ac34f09fa403a7e9c33f04e6078a7e7c01102b2057c057976a9f8b0314bc24fbb87ee081a7d7cf9d09e63eda783cf011e0e13cc7824fa1821600a402992a318e664627c8c2c100960912438c31d10e13dfe36c93ae90e321c41154f6d809a4c3a7abd3230e793d0e10082030766157410e4ee3891a044a74ac1ad036e338225cc4b911af008c46b4e2f8b2a54326d2c5ad247e151c3658c989af316b42c9848d25b934061fa870898c70f549a94bdf8b46304a5eec5a901965cc23b6c5810eda4f7a5dcc2fd0ed12e262c0874917711dce25085410a4108ee20a93d681ab08cca4d4047806e13aa022c3b11321007e11d95c6802f01147e280171f2211ac680845d1f424dbc7e787730be63db4354885d008a3f1400b8f9108d6340422e8fa1003e3d0c7b6936f08ce3eec023850f1dc64be406a4047808a3f1400b8f9108d6340422e938b1f41007e5c48f7f002e3e440228fc508ba3e843b984671f7611ac680801f039a074c7718e9524ea1ed434c932f008d007e00b8f91008a) (q (ReplayFast.packedGroup 6 0x66560988e92b317246c60183990b66154aaf9cf611c463d3c79d8f951ae63e1248dc5b30922246a4f7c9ef09d1246e60184290732246c955d69101d616bcb2195db01025e6248dc91b18060e64d02492d885e15e248dcc0307d607ac214839307321d0c2d980e5123616648b892a93316109c1038fcf015e12446018393071a0faccca975b2be603ac23997b1264a24ae13a8dc09237300c495988f07260e642d984910d0a3e947d6853d123624b449f492b980610a41c9838d073207ac60183eb0b66674424c8f61125616648b892a9084e081c7e780af2ea61d54cca975b27ae0aac3a092ab2dce3e1431784671f4d665607597b1322a6652495c53d125547be8f799e30569685606580cd134d640600780092e426402c51c3d131465d6c2904c4b8ae6312ad09d3ef0a396846ce88f8508d233d2d07c1af199d682e02e805304fd67ae20785af03da0874ba980930a15068e0d18ccf19de06e467b53ad8bbe4eb2c49d8931f7212ec7c355b5ab6a3e5a958d2b133d644c4354913ab3d71a943579132a45707bc9155447a88e0ada495c5b333d60bac49552afa3fe4abc2915a05af6249cc906cc272c7132ae2d1920d195567ae29b8910b31b0ae430782b2b1d71284c75596993a2275c4d785a1327d628e2b8971b07a162260088c49012d5a56143998c9897129cb8d95f30bd5300e4788ab318966814b4a874331125af441f898f158a0f64b03809f0b421e743d198a323161e244a0960118062754cf58a56b1131d0cc4496bc98972accd059a052d2a1d0ca468597312a1bac33b94db07f265a414292393352263c5628a7900664a8c6258bf1152965a6b4a9a050e86682ca4685970cee536c4c799df32d2295ad06ca2f148e04cc4ac5a0bad7a5a524bac3e107be25d2c5dc5830a6e62ea8eac57f24da475423c573f85fa04b4b9f5a0988da119c69758a38b06628ad03c53d163d6816d028ab2b06f1684c1b5a05ad2a680e3a58adeacd71e6cb355a01a9225772cf7d9ef1f8d5a56b4a8ab2ae274f9c8b74c418b2e3102aeec28507e20ad4aee9712845b08b47c959ffafd61d62116d233045967f631796e6ad2b5a54478557b87e255eaa6ec43d0c225372cfdc4a10a3a018c97e59f987fe26e21b5c36b082d67ce3188522b21f154c7d258c785ce631ab4ad9f32d29058ec878162ad2b5a544c740c3818a030acfbc687091167d61a18526b3e70f642c1916f108a1e7c1d859f18b02160c4ba59ef88ba3e8acf6c3bf2b6167ae1fc8415247266a4cf180c2b3bf29e4cef8ac4b3d3500415b579d87f2157c253873d335647d2973c1850b5e5e7497359e78c12192a11dc2850475679604f8972b3c700cc95159e1873624847c059dfad9a263aceecf951f4e11742328f85005e33d2cedc5b32b4d6766cec9881b3b61174c4059db9f3211ac67959d99f063e242328cf0ad1f07bcb4759d7805e00e40ed59d58e121b7c28e5883938a16fc54f4c7f86fa31fab0bc39b1242585a465c3d93259225ec41802f1ee1215e42b88a3112e04b446559d385720adc01b9298b3a316ccce7c4991f4967361fb8426af07168cbc15137a26e44d475f90c9097617f436c8870b397184c13d59c98ce2671ea039614b38b19549fac09308e5248649093f514fd632e17982e714a524869fa8920833306640c880109243632c49059c394c22ac43778a9aab9b57341595695ad2a23c2ce0c3f703d60f44af982850d3957aeaf59438a7b7157c9ed59bf91ba23bc37788ccabd752e4af558b991ba14e444c48df8b0215f446f55f98e2a1c4c2f543a38746306aaa1d5432bf262e485b59bda532025a05bc0af016d66eecdb892306fa2472cdcc3db14f566de1c098cb87062972ac8d591319566d636482b6816f02dcab759b38ac2025ab14c2852c5166c6980942123c566be0158208b35b129c374599b801e12a4a28562987ee58a2b28c285237a5494b28999aaa4b0e5c11780772a494c8e1ea932295f30f5457c59938312664acd5c6790e1166a633b91c8b34f16ec4278807334b2504c7d8a78ad2b15fcb4a58498312147c02c81daad2b5a54c248ab2b3470c249eb59a188762b0accdc0af002163ae1fb855f09523eec21380b702bd5a56b4a89d4afd708bc91c49abb1f626aab4ad99b0b5e2acccc596952c826674bf591e9013202bcab7821b018a25045628a5705ce63aab4ad99b15662504ab1998b14f22b1454a83d5070615f429c83ff2d29662eab185af07ee07ac2508599263a4aa48b8998b17ce51fc2138fcf233a0f0c02f85790a4e666623985e90bca1c62ccbd2d32c2a19dc3ae57ebaac66674c0f857f33325fac1ed99a10a72665c52457eb952e29648b7838105ce5faacd0d81f07b6668451d85a107021dbacd0c3db05ce16848cb5999922e66644a1599f81024f94029821ab33b16bc20a919b043a063cae5599b93aa0fdc1029557166e0ff4ccd8ab314ae2b8c56282e72a2215f42d0926107aa29e2ccdd55707fa2cdc2c08ab314ae66661ed999785ce4b2aa18c37d0dde50c2a55c1892955665602c8522b32705fc00859918b421db2cc7c8f30e8a23b2a22c2b3056e180ca22492d8dde24b2cc6c0af012e15847dd598ba2e24d42cc4d4550a4157de1fb95f6b1bb6374ab45987a8aa4bf2cc2c5a30eea32aacc1c38d23a15296c8894a5067d660611791bd056e) (ReplayFast.packedGroup 6 0x48dc023449f87fe4892094c12911965af2094c8cb156604a4ab785a114aa47cc4f1447187ae588a094cab3119604a42bf8c032eea11c4ab1981f093e1bcc436880510765f1c2aa486db1f628a4c3d8a308de72454488890d2862243a24fd56308e215fc48e857f0b4216f4cdd884f100e63eccdc8420825304a424f895d0afe16842de8667908a1e7cbab449f88025e7c2bf85a124c20b845124129a312245c4ae857f0b4216f442291930f3e210c27881e50b82596ca0b812914aa1c84ba6961b0fee199c36d849f10da1bca956d92f10894626200857f0b4216f4422884f100e263c1ec842106f6669457183f12311240ec3d8a8e9197295c55988cb0e864ab4997890329b6196c51288f129ce0284c548786a55b1d0c956857f080225044c78a2505c2029c9af972f107e29e2956c74b0e8616842bf8941131e2b7ca46859710ee2b1495685b89197295c465932f156655be2bf85a10b7a213c4038a2525671004ab749038b664aca465cab3119615fc60b85a10b7a21143cf989e91eb240c94688f4982f10042bf85a10b7a213c4038c1712aa55be170968a982f305c51252ad903a596a465c57f156616842de88450f3e232cab789170cee25641fc87230b5e07b49ea965b01320ae4143828908e64ab4523556f8cee15fc2d085bd109e201c422879f0802263c9ea80992c266692465c57f0b4216f4422879f0b661d74465891712ba596ca0b8a47107e28ba465c57f0b4216f44278807108a1e7c20088cb131e669441f956e919723f4465893cb13f2564babd28d13c159a61ec96c8aadf0f64b2d992d1579539e05082e32cd14d4634586b4a65f52746014a5f8d162aba498c12f14bd1ad633286b4923b16bc4a1891d26a2036c06b9201305e0ecc0588930923b11c4ab1891ca3cf00ac086491db37655bc491891d125e242c37782fd07ee02d4a7391e6910b0f5c44252b3a5664cbaab7c3db2ead4e4ea6291bca6a316642d7935101622d9a238c5af272611c405880ab057a55bc10d44718b5e4e4cc4f8b572ade0af4238589f87e6054410046b585ca1ad2997c5af0e46536c2cd91e92ae22c3c997989ea56716bc0f587592566166c1fd91e92a1e55c4c4f813f25524cbcccd8b0f338d68ce5109a318cc2289a51fda31147e0bc44ed5a3185d60b8c4ff59b381422802bfad7f514852c462d091f288e3466c1df99b316cd0a3e238828e93bf0bcc58882ed13bd66be4f297308413090401b80330411279601499ae92eb5e7c4ba89e4847308e430b802f04f568be50181f8b45b09bc30b5a2984f209fc016808088530a142144c3f815230fcc105189a3264622d0fd4a911596876318851c85eb0bd4478564f805a00acc88964ea953034c4625415818a0594bda5189a9524622021c04303525052bdcd1ff2f7168463899714b30748dc90a82b4b24f638432556d18c525b4217acc0305ea5284c93593598b60a14131825116ee526c6249707299d3c266ab8eab9e4606a47624e3f9d563c22654cca91c7d649e60182f507d6687c219583795c6591c4c7575b94f261e44c7572f931e60dc56252ad8942165c2bc4af5b43a148a30dd40b0c360b0c57a4dcb8b421222618d29905652e7e68880f31b951cee8fa873b0b2e557a5cec39904fd20f61ce82128853096cc9a8b6107a10bd660184292902300c214998305e90c96940825b173d0bd6601842915de103414283eb0b66474441e8b9d05ea0c94add823d324e2dda17ac69f23a2103414282bf07d61064149971b2ec64a0c61883d134565d6c00b972f04c663cc35d86c324463d8476b8f4f007e0bd41a792acae5f0a145bb949b0d765acab8dc28507d6176c94086bb04c60ad25ced1d115de103414283eb0eaa125439193d734525d8c9418b9d064a0c9c159950f25452e76206828507d60c3c8ed98f32d665cba41ec42918062bbcb8d85af081a08740c79413107a474414283eb0832488c35d8b9d31e55c6e601941301c266742d7840d050a0fac2d987550e464f5cab891ef0e6a19e4250971b2ca6593cd0851ef850a0fac8f747358e6a19c4a285a2b80b6484ad14d8c52f612bbe0548aef187f196c61f4b9d8d3e0a1415f829304c6526c36492151ec23cec5ce8f84b26b0c2c12e9934b42316cc24c85533421689e90481e2b44b0c94159587d894261f2b67c6032d9d688e1e28125253147762f191dcb4431aa47d547bf9c8240cc07b8d2486930b041a487bf1f2110a6601842907d610b4d0fc40f01d616cc2489a151c4558be118962eb43b129c38c5a1b845e6866c8891bcb42f1284ce8998b010168161438096b3cf4a6c2718740b3c71cccce959d1805e00ac273598b80aa0164a4f58438b2e58cc3a0865924cd5dae9aa851ea94b08bca5252aba6024aaaaf9d30128aa0dd231cc1910c714aae60e891b84fe679c13b44298b661244214449781ee387a214cc03092e246ccc5842907324aac601839307320a4cbd8826904de5dac2ae92732f6200a4040800d00b268149cc85f12be55dae60197b1073209a434f874301ca0fac20c829324e65ec4014808100b268142cc976b1ec23e547a798431f55125e2d9849718060e6414999d101d63d8471192732f625b4c13a826904de00a47d380810d5e01647d491b52be5674648d8c03085216bca09821d2bb65a449f297989ed738b47b580f719fd))) (q (ReplayFast.packedGroup 6 0x168cc8d8a24af4704a4c4d857f152a05acbd1589b850a0fac206838731362e8406c80dd2ba2692e9eb83090022531411882b2b137168c53b989b252169262d19290b48f21143cf928d13356916422879f282e210c8c5926b050a691454b9a410cee2fcad22d6b9070e29ead21d417251a27c2d20c843108a462c3cf926b347f505c52e5a3d8b461d0c2dc989d108629e48c598d1347349ac54a5873825268e43a194a1131e61cc512561b8132586ad1cc12934721bcad1dc111022600a40605a398b420fac94888452d82263a1aac28516ee6084cc6842f06a921a643485b6b43f5a3c0085a0795c2687c560999114e966ee29b876cb203204cab458b9932262344aa58ad903a50c2094ca570afe04a2b3ccba7251a289aaedd49d131d51ce32d98ac97072a545c18a2491eb4a3405396788e8b288c3a28a1c89df2b7c3a28ae28253250409484ef11ea576ca39587580f609eaaedc74313aa103c2d78a1b043a10cc21a898f02ca0fa41bd928d014e29e43d187a1025a204c3cd81bd037e11a4936547391ea04a427794118e862754b7b8a2497cf168c54a898f17075aec93548f5928204a427788f508122a540b59a0691eb1d0c20598d123fa25044c78a79282e2e0c3ce48c7a9b619ccc47820925a619b493383ed23d24aa4932864704b201d413d409587de1c8c2d7840f03da1284c45859723ea1cf42bc866d08e6024c04a8197282122c6c3a84888f1b196ca3944ef89de1e3445888c70142514c52a48c791621e3447a82f509de04a4aed88c691631e3447a82f513c11e362bf812909de23d44588be7330a0bd4bdc950905c60284d1c878d13a616bcc149675018a04043c3880f232611fc33289050a722afa3c6c0a105c603343c657b985ea28925f3c2f517ce23bcaedd4d923e622342ce85a310761554c5c88ad305268ea5f3c2f5117122c627788f505ea2f9c45889e12bc62952458c8c7162222c2a3ec8f329b222f24a2c0a112892f9e47a84ef025268e45f3947d2bb616bcc148876abb716849488843231666eaa3ec3ed05ea576c20785af2cea0874ab195bf28fa157cbdc55db85ea68f25f3c529347223d417a84ef347a16bc09496752d22103cc8083ed03d60bd45f395db2b6256fcc2880910ac6057c193941ab47b155442291931086462c9348914b47722e447792eb114968e647a84ef0b424a4442288f1346f1e7cc1b547d9f4a3ef47a88f630d8651f2af4cc5513c1504e2d093e7903a4a4248ac91513a528c652c94d913c527668c28a32922f275c4d796ff13a12456a6c899a91eb5ffc518812909de4f9c4ec88f52c5a269247ac555108e1e6c4d2840f0b5e504cb21821d031e059415e88f52836499448b837b235e614247ac555108a256448a88f5046257a24ecc12914624f9c4ec83ed0aaa210c40c85b313aa103c2d798292cea590c10e818f0aa60314932986f1b96081c22386873372157cbb549d9825228c49f389d9346b58b44ea59b5b36a04529f3c57f04164f9cc8989169287250cc188a96b0f325b4c1888fca7cf4f9c2aa4a31affe04a4c998129230a2766bad8940922b2454c3c8a3091eb1554422879f251a23d4c3c89d8b44b3d847d582c31e9d24eec0b810c920b2414a6c893a921319843328908933b1984332899cb3d7198433289f8b3733d8c7a8947d85863eda277d7ff28fa04a43a799b90b6613bacdcc12928fa66e42aa88450f3e210c8c5874f0b665b847de8553312249a4cfc59b9825251f43a785b3337213be2cd92d3273213bc7de59b9825251f43a7857f2dc266e2a3ed7ff28f908fea62963305720adc1449299047e17aacd4c96d251a27eabb5d76b0a39643e9619390a8fb16cc24787230252643c2cb84a128fa66a2ceed269129151f60f6840f0b5e15e4a09821d1f4a67ac049850f08e667742f0947cb21f16ccc875a1f927a14e456059f9933e4a344a459b9b372245aae4d5652b9122fe45d88beb3cf295ccddd26913a966e6c89895d31a261e451959a98afe16842de8843231666a452b989913a966a64e6926914a565ce2d09290b22728ecc1889a6b15f6854d0f589f8072679ac44d29931115e76250979ca97f0fdca5f574583de5d12bf6c2f132e55f1e3a597eca4eb101cc894fa19f424bd243ec2ed10f931f627b927497670e0c63e4a3f8b3e2eca126c04d049926d63a389b493bf28fc07889deae7f0f7cb9f55278066549aa65c3f1299557de1cb95f6966314ac59853af88264eba9b1c60326c5534e29794d2af3f100ccfc575787f266a2b34c2f5159d30e62088c3895df03c4577562387261a12b0dd1d1050a1034c1083eb34490b261eb82c8911f0f5c4474bb38afa2eca5d8c40317610936314824caa6b14cca9a479180461e42b06c3f12c19539e2d398aea863160c2dc535f87f219dc3a0532f8802100c4d3518981660452601c40111912fbe2c083db0edd2e262c183d90edd28a61c0966890db0fd4ab2873c8253295c436812915665af44ea84010e961d0c4a08adf1452165c41f948d14f228941c183d505c22fbc20e4a298afe168c43b98a0936b1984ba6486d90da295a48ec3d90b8206acacb486d8afe21b409489d501a65e12488c2e90cc22e22487c287051211ca486d16d1369232e54094d913e521b6094857f2a8a16f4421918b24d226f2379c98f25d62892023c0b3056e) (q (ReplayFast.packedGroup 6 0x59e12d806d139902260368041115901b612d80410b6601b43ae99da80db243412d804105ea04a4421918b0b4649ac422880f0afe0afc036808932f227ea044c40d108620648c580cb0912083c3438165071a093caea8c9280db168c4248789108a203c4218819231615fc51095a501961224c3780a1074e083c07e862508fe02240b4816700da1a344308766921b0104478425b8afe45bc48e804105ea04a4422884f2326201c12d8baf122a4c3c2cd83fb23d2570c04688ad17e226f448682ed1335096e2d98041175e5864421918b0b4649ac48e81eb05ea04a412d859b07f647a4ae1808d2ace2a54949c4112525559e42788072c2e2aca12dc04104b522a654b91f313f5227644e80a7115124762bf916f00820bd4422879f33f2213c40388450f3e210c8c5891d00822ebc422879f05ea5eba5d7c04102525ae412dc84523260bd4d2740418082096c4ea4355902a1faa12dc5a30afe14f42dc404184b601041aa85b32d961d0ca6d865b108a203c5d754c184be0b629e6c28527993f3e9158fcea42b10440f583f7050a02d48e4998d249a533ca4895fa84b7096c4ea4a5b851a0b5a41ec0d901ba004212dc5a32522096c020883d0b46210c8c5926b151e213c4038355242a63344fb88452326168c421918b24d62a3c2bf89b5109e201c09485b307ee0a1405a93cd23922a4c2cd8a5b2caa665a52dc40331f6168c8c5926b14b548561aa883d0b46210c8c5926b14fd20f6d2481290082168c41e84031086462c10980c51ef2104412d81eb06aa16cc90a83fb2ace0c0c989875d2981559e094804104b6210c41e85a30806462c10980c51ef2213c40398fb13da60ac5385381849e4e045f852158b46100c90a5527908a464cd2754c18b36536c6f8886ca8e710bc214425b808204a441e94730b46549c2d1929108220fec2cd84030b4607ac421884f2316201c2df821302ca0314b0b83032626096c16c83790d221c4cab397c084b71c8c0f583fb08220c0c1e8828b2626097412d95652bae5302b0bc403334951ce41e85a3008204a4a399527a522210c8c59a38a8e7100c2d19291242b210c422918b2326084c0629a4f1ef310440f583f7050a02d47bc924d1707663461b490194ee53644f6483d86aa2aca116c79f12ee2ad4a0b96c107e22992020c355045a010424fda0315650106020897500820d54bff404186aa08b409480410b66585c41e880f07e20a1424f483d908a65ca24fc22f237a51cc15a423f84ca0432020c129050a0d542d99619045a10443ae804117c61fec751996901b203741fc9a4a8083104414285b32c321d745f187fb093e0fe45d093d7249a036406e8309047e531400885df04ba1cec159803b005a478c0208f930c5a620224fc5b32c322f8c3fd857f093e3e0475197a3018a552c559449f8b460dec75180c53492210ca93918b107908b62d983550252240424f822d0e865b2c4ea85a3242a2e0c4c752158b6648e4bab8677312a523430985972cba248419b86f729221b440858553034508b64ea822d12024852116c9d50b4624041aa857f025208b4bab80992522210c422918b0f3e49ac4b693d5150559762d985530a7a3dda116c12901e216cc3ac822d33c1127e4808355025216cc1cd849f0e865b2c4ea97eb107e168c43b8a02893f04a4480835507360dec2d980f1045a48544dc8949133e127c4e052158b4666a4948422db3fe3dbc188869f057e0a4c142822f07e20bdc5f98f45242a08b43ed4901920227524bad41333f1240609483550b4624044ba965d2fff168c9488843108a213c8c5879f100e5ebc48ec5bf123a263ab2ed7ff14071d0c2bf8a03107e263cc1a928d140a596c5064a038afe263cc1a9a4292eb1c8c208828507f25d5c5d080b3015a0374008922b0c7124060948355120225d42d996cb0eb23e0429e85a30afe16ec421884523161e7cc5c8a0303ee4a340d585bf140925d60948355071224042d996cb0eb225d47c0965d2f4706e40dd81b31d2e340c772807b0e0d59762d1857f0b7621143cf9a43317125d64ba85b32d96168c1bd92912a4f16ccb65884f100e565c55949018b665b2c2d197111d464a4434380c5108620646e5435582521034bd191fd0e86506c2d98355326a638cc6f91e90132549c48098bf2cba196c2bf85a131b962fec7181292f460d542d9993531be549c48091e90132543cab8840d23fa1d0c1f681eb02be046c9899a54aa4f47a4c5f952734a169562cd872303d615fcccd859d139a16dc422880f1336694e3329568b1c716cc09497a306aa64d420691fd0e86638cc6f9a55263a694ad2ad1e9081a47f43a1952734a2694e43b857f30622a52d28c40d2552094403a80dd05b20b54c27828d0d25637e2d981292f460d54c6f5935881a47f4a4e8754b1c764ccbd1435582525e8c1aa96b913a6638c480840d23fa1d0cc79988d133563ce206941b23fa0fb47bc99350d7663ca954c3ed30764aa49324355af4604a420691fd0e86168c9488843108a462c8c9926b152a5ae4206941b23fa1d0c1f68355349f2b8ca6c8a24b1c710348fe83ed30764aa4932825101ba50bcc39c6c305b10d5605a8354af475e8cc398129349e13bcc718128b49f5ae457159a9908621148c5879f24d666a2d26c3ef2dca2e0ad22c5a30afe69142dc57a393aa263cc3997a33137) (ReplayFast.packedGroup 6 0x694c51248678b6663a235ac8fb0b661ad406f976d17fe15749cc8b65091e044a35acacb142a199452686b526a260ec433809931511ad62bf8acb324228545268ab90b421ad429c88688e8b0104c0a83ed0afe16cc56785330b6e211c3cd874528e24a541bd87552a1e049c4ea85332de123ee20780b5268e61442ae941b2c86490410e48a9a35e4e622edc0df0de515564a189d6870f08b4020855503da24142cf8533070e25dc5578bcd32362114502989d232629942638ab50e46176c20a80df17fe0a14b4d8c6a8bb7290c2d980ed14be49221c3c98f070e15fc2cf85330b76211c3cd88450f3e010445480df17fe176c0b295e72b56690c06096a9021a0decba048a98a662b7c0f280ed14ae15fc2cf85bb1086206445443878afe167c29985bb108a1e7c491898f0afe167c29985bb108a464c3cf81e5282e131c47d82bf01be0e1a47dc57f0b3e16ec421881913b203b4454c68b17ae122424293b7018a13e49cb801726aa3d1a2edc0df07d647442ed928123b647645a9826329351556116857f0082605445485330b761554421884512ee270447d8aaf23161e7c8c9942d3062131cbd780c515062e8455a4555b02a24e44ea857f0a6616ec422879f18161554c3c99a934820e74c89961b03f124e629991852eb50e1e2bf991b282e0e1c4ec8ba1230a27c21c3ca7b070e2962491c98b282e461453a48a9b02a15fc553898713964a44421884523161e7c9359417151a461453742918e4647a4ab882910156064c5ff486184362d9408646f38826466c10c855d2aaa60cc0c6926510fe043401582028a97104caaa919b043a035c8ce818d0056674c08a86c90a963ef2116c041045a2184559840d23fa1bcc06f976d17fe15749cc91f10232499402a806130e6044a379c40d28360dec60491fd07da63cc2bf85b3302a1bcc29985bb10862114423918b23261e6c48a816d306250b40df81c1018a049c034842702261664361854d11520b641b08ed88de7605494888452326103460498f30de521864308ab2852347a4055950f07f6166c0f584132aaa49949059507052219b4ce34861845a15fc02087452dc2218456789078b3e14cca9385ba90c3103ca0d8a1b016a4d1cbba98510aba59d410e80d7233a2e9401599b48de72b34a6c8a10845b263c4308041045a1bcc2bf95612eee16ec422879f282e037c20a81ed2f5e0a149038a61047a0fc4add94908de708b443096e10de6037cb7b971b23a108b6430857f0082605448397770b76210c422918b0f3e505c4e08aa72f5e29941168c0b02da5f741ce96593105241e0209815120a2f3429996b9108a1e7c94691930afe241c48a9a43144e384ccd4490787d65b04d2289d6920b01045674767aef21d9a47dc9c114861554553486180821d145598acf081e14cc8c3975a8e8b15fc3a24767951a60c44e5474593aa295c56785558812302a29ec7fd17765a2a094d2f504f5025624a997080db249c3a5893880830254036849f012a04a402085af2eda0bd403687430a7a0fbcb13453d8e861d14cc780a114361a042d98495017e37dc13ec665287502564a0809511f601b4094804104fa273c47880a10e8616bc20a857f0aaa536c32d9569101e211429e8b728aab2acc4c7919b018a21f213ec0952d7a01b204ac8fb05ea010403687431436273c45f827d012a15fcb97427d8e86286c478898f251a1e8c409827c82cf0a6418f406d82ce01b447d85550ece226c49e82ed32ed1d9e0b388fb0b6601b424a82f50aaa01042d09291108a1e7c8c98767125262ac430406d920a23ec2aa857f00da059c1eb85a11136248c176893e82cf23ec17a8555120d01b62aa8927025201042aa88fb05ea241c03698ab0b42059a036c5a12d7201b247ac66505de23d252dc665155924fe1ff92608aab15542bf893f120a273c1eb82ed152a0ffc965491d870223422aac55511f601042bf891d14b662ac5d791c101422abc332916f29fb62a442251c1b156236a5d7d8ab05ea281252dc55511f60bd42d980bf127e273c05096ee944302842bf928d0f46204c23f866515bd273e47d97b8927f23ec478491d8aaa23ec486c5b30eaa569a2aac90d11f60104094855531562aca480c2350501155617a85af144a155455a88db0142514a2aac4153052506c10e887706f605942aa8845108e464c3cd94d9037e2b1c09893d31201243648681292d722aca486c8fb05ea16842bf85bd108a1e7c48691f3251a2632486d80911e12426ce28a5b08e52416ab18040812b1d3c39185af03da165c04a94fd0cda666a47dc0410b5e5db409448f98b424a44454884f07fe0e04ac546f38de62b8a47ac3d723820e9c47a435586460d54ab4404180822502436c0b523792186340890512123ea23b3d28d11f11a3617683d7181d059e8f9893e80db15fc2de91f3108a5eb447d404193aa01b40b3849f0b6601040b3890d00da1d0c17a81292d962894050868d0b36536c96991e9261e55c4a87866d2fd2096c436926702bd1a3651280bf1b2a0bb4559425b8d225a7a0b3c167025201b43a1948709dd059e09496b9121a168c036804105ea28940b3825b152a49ac3d5880f04fb566c571425b8e865cca0b3ca250e8610d41c68be68113266433489ce80db65cc0448845101e15fc0b3997900d905a6127827c80db010417a806d1335)))) (q (q (ReplayFast.packedGroup 6 0x634567859f0a6616ec4218847109e462c3cd8807301608fc21081bf117a11c446a41bf882a14cc06f8219233605942ae94a3024e248c0df4421933e11c44dc423f8b3e14cc2dd884f100e607c1d18381047d0e8e4fd92b3147508fe2cf85330b76211c3cd876f07ae0f6c4fd8a2702de53a20c6c57f336e059c0c68acf11aa167c2999886831b06340b399b70afe08fc2cf85330ede16ecbcf88470f362ffc0b294e911f108feca78a8d08421ff4402918b1076314c4e5976d0b3a4a420c6c167336e15fcc0f8acf0b3e14cc3b7416787ae0f544f8413f8afe059c09f88f1050a21b209fc18d11e20fdc05a823f0b3e14cc60585bb109e201c1d19641268e08042ae813f057a21821d1d913137245b4c3d961305d2155433b89d0847f02d4acf83f7151a2ae43b383810a7252745689641040261ec093813f100259ac5ab4167831a66dc0b3418d87fa0ffcc0f979f11aa0a1406f80b505aa08fc9e641678afe059c2cf85330ede0f6c1ea8a7b293a233a0b3c8e314de5274bba8ad117662ae2071c243045a15fc02080e302ce0fcc2ed8acf0b3e14cc2dd8843108a462c8c9980b031a22bca3e8723074506364ea80df2eda55545ff855d0ad206349d195068bb7038c2bf8acf0b3e14cc2dd8843108a213c8c59193100e602c45485db0de722f495988c88bb755542ed859b23d202aca8345dbaaaa0c0c51892b3144e36ec1c4968d0dd65ef406b86f282cf0104116824301c615fc567859f0a6616ec4218845109e462c3f2880f2326201cc0588f102ce176c4ea416791c215fc4f18a3314620f5c1c198fb23d2543c21283a50132049c0b3847e91c3100495998fb13e122a64cf92b3134d038e2bf83f71152167c29985bb108a209c0718903263a23842a5c303071208bc19c96832611038e454857f0b3e14cc2dd88432316602c422919303d6152c208828511f622bc46783d501c623cc9eb83092c52572c75140e3adfe1cbc07188ec91f74854a4e8f7901be245a2a5c8a90afe167c29985bb1086462cc05884f100e21148c9854b119e300cc7d454b8a9663ec200949d2eea29645d98a488a9702d41fb857f0b6626bca4e977514f63eec10089b50aba152cd0348a991c6168447d88a914de240e05a8389045e46f4c8882872bae01d412a94c291f7650c4e480df1ef122a6c7d88a7900a20ec9484243845a15fc0208243159e30542998845109e1e7c403960711f6229c454896d127a0e04c3d895d2f8e2644bf5898a91f703c445f80bf18b22552453cacf182a21143cf96070afe210c40c85330b3e229c4ae890711f5229e7519711018a67da121c98f045a01041218acf0afe167c29985bb085321143cf839fa51a2892121c57f120622a4567859f0a6616ec421884f23161fb4403980b127a10a4453894912ba25b4142841501be0e041ff816f05aa5b24121839e885316ec422879f07e20f640fc9659013210a449c83fd07fe607cbcf88d5150e0a1406f81ed2d5e56ec5c1493987b216ec4278807127110a61ec85bb108a0fc421483ff303e5b0454b44298b76213c403884508420e042148a96927b167c299893d127f0f644c7493d8b76213c403840112731084491c381152922a6cdb88a90b3e14cc2dd88450f3e248c1ff9a3f12d9248e2dd884f100e63ec3b783d912c922a6ca788a8920715fc4818303159e167c29985bb108621148c5879f3016241c4918723127225248d9895c92731c8c18184190b660f640fc9659013224e48d998fd149124e64d398210ff5248e2bf859f0a6616ec421918b3016241c42291930606248c4a4895d132246cc1ed872f0cb66302491c3d90afe167c29985bb108a1e7c0fc80991086462cc05890706060fc4491893907e20a14c6c91b2927315fc2cf8533120e295a491c9d72d82269a483c401131e16ec422879f06060fc41ec85c10ede049c1bd94c8920723ec2bf89030b3e14cc2dd88450f3e241c421918b301623c44ea80df1d45241e519957312b9240e2bf8a6f130e504ca0b48fb8afe1004454859f0a66669a454ca6f18da261a433c3c5076e0cf23a2cbc503f11ad61ed8c79120510a68c983db1b761cbc5d5876e81c7196c071422d845a2aca1d1d57f05160e1e18183892d1a064c64940e3850a104c1fb81eb23920ad4c6080af08520f4416a80e3161108b61168041159e14cc2d98387092a15447d243878746010456786b5070e15fc48346b580820e8c56785330b661d1435a931d0a9a673a35ac04107462b3c3a2857f0b3e14cc2dd88470f362b7c53c993f15c6166c35a47458a6615fc433874490d34c744e2486790ce60c4d1a4867a30a2a523a2d88f0b3e14cc2dd88470f362b8c53c94d3158a166435ad933152a05bc1bf88a88747010447883a30d6a263c5108a248d6b22fc3a286b5130e25542cf91f313221d3ca3d46b58d6a4a34b3c9549311628323a2c98f0afe690c35ac79f108a2f3456743a38afe23c4b3485330b3e16e4422879f07461ad41f5898f2c9651ec1c9812729491ad6299975a874715fc47896690a66167c2dc9a3710890e1e29985b30e9e4b4ccba950e845b010411683870d6a55845538aaf0a6615fc2db8845101e0e8c5028665108255a4ba88ab48747464ca4e9775156a2a7ca76849d07451ad60208745326623ec35a859f0a6615fc56f85b7108a203c43391e90132) (q (ReplayFast.packedGroup 6 0x93cb6c8ea3072225924c9d8d71ecd25e6039801092cb037406c8c450021258614289608fdf1eacadc47ad80fe043209dc13b02960042242c59b2356535c1a8d4db283a4b4a095d5390f5a1fbc3d7877102ea16a4201837d05fa318c09583510d564dfc2424961aa4a4e4a4a1c3912db524f61178397343124e62a19376924b528434049198b261d442eb43e5887641121d6c58b0e4219a417680a12b364fe440b83ad0fa60f9248bc5a52a3d24562c2995892231694c5849078ea65bda438c2d504d2044a3d8c38d236d1dae2c884e88ed30ac413d439d876e0a2cae142ffaec66102164c4491f290a86438845081a348f492a86d4819f18cc16c40a58e42079c1ce866905c20a0c1ed84010f561ec43e691930ed20b24b5b82a126e20bfc06880cf014a17fc3b587bd0455240e053966f25191cc62c58730873b10041be82fd146e0e7247dc58d0cca029c946945708fd23e647b86ab2e4d23de9b08f6891db0df493a48eb8b1a4f52470c51f0a46129c8e9969c8577500415d48c787f219e4302874091673d8c7b284671eb922a6864912508d23532453c45506865e22438c0710ecd21b61428411334521a66ac8dbf1869211e47b8925026624623b3c63726020b623a7c11700051cc6170840117ed1cbe2c589b48a97152ca0b45db8bfe21c22aac5812e991076bf496b103390fa63a788c6864b0e0c1ea841c8487100cc1640e3864a038c3a1824329b6196c0208acf0a665d442cf857f29fa16e2121c32501c6090c3a1857f0082263c567859f0a660fa2277c82d15890fa62dc989d108a29e43cf883f2cb62b121cec3d7080234b2192c2432d5a038a121c3250486127c0714325864a038c3a18a1b008213bc1ce857f159e28944c7859f073f60d4946439d8bb60c96121839d064a010407183e9159e1d0ca6d92d30c1619fc27798150afe16e4421918b13aa307ca1683fd081203143298a56864b090c1f4839d0082038c27798150afe2b3c24f85b91086462c4ea8723183e50b49358409018a2a541928a56873b01042779815073a15fc2dc88450f3e0e7c4c7439d8082090c1f484ef0739152e096968689df14cc567439db02a2b3c4ea857f02da16e458f8843108a0e74204840723161e7ca1680c5152a263c52b83b1174223c21f4c4ef01c5090e2a580e30e86010412183e90aaa5cd455946b594865fd4a9045558a960fa4559804101c6090c3a183fb0aaa2b3c299857f13aa23c40b68cab163e295c20396bf071a2a522aac74300824b4c1fd859b0b6647f4a439399086a47a4ab8840b24a25994055819f0e36231cca89541002e5dec1308ed91ea22d8cc8b43e987d20104071854b04862b3c2cf85331406038c02096e104850fa602080e30a96090c5678533302a0fa4501454da62a5eba1f4c04101c6152cc0a8243131e1d0cd2689d484871d0c2d996cb159e14cc121859f143616ccb65840f0e8610c42a64243959e14cc2d996cb144a60544ea816d07d2090c5128acf302a0fa453c83dd13aa2b3c0b681e70b665b2c3a191fd1bd20ff42058a57183e067c54a82830f562e645dc43e993aa16ccb6587430aaa0fa49dc8be68aab14cc2a6c98f313a29e22a5c04101c6152c2aa854d0e8652342cb98950dd619dca6d85db12ee2a7c09795348bb7038c3a196f68aab1d0cb7b8aa28a9b038c3a185b32dee5b2a2a5c54b01c61d0ca4685970cee536c02085b32ef615342aa85db13aa05b476c92ef24de25cc64a8a9a8bb7038c3a1948d0b2e01042d9854d2ef627540718743008205b4398819f1db1155655187430cee536ca4685972ef660542bf96b9130e272c5268409163e62740b58a6f31a22a322a5c04101c62754567816d0a6616ccb6587430afe68f458f898f07fa47f229cc2e905ce23aa280c9df116511c61c48efe8843268c177899287531684453438788022442190c6eb2df655a217dc39d0761090e98e854d1db246140cf422d8cca68c20c6ca07157d04fe2808961026225e2071c041045a038c5678c15109e201c09f818d12460bea0c6c13f045a038c02080f1159e305442291930afe539c121818d06420ea41f9841103d60e1c61c80e1051655ac31a994087530fcc0f589150e46166cae183a585164a4a190c22d037e08b40718041159e30544278807027e0bee212823f85da28920c6c13f045a01045678c15109e201c51292b314ad04fe11680e300822b3c60a884f100e14cc2cf857f29ce090c0c6813f047e0bec61986b512460fdc14281eb082a56ec61997c715c258a411787232302579433c95cb186d0bee56785330b66067c4dc816f263a153476c423f850a30544278807108a464c40787e5108614cc2cf857f29ce07accdb97c7047e10541d293d705f629e42cd83d515f22a3c91c832126bd0e96cdb83a514ba61ec53d43a587ee15fc1ea8af931f62a5c1d283a907562ecc6dd872f150e1bac32d91d50b32526c3fb84390446126cb8b84ec847f5e7c4d5413f959e30544278807124604fa0c6c041159e30544218819031a3a8cb8880c50d0e372a0c6c24307ee08b40718041159e30544278807108a209c2bf94e7031a08fc98e84212b3a52fc2a58723158d10862a58a48847f0fdc2a58868831b08b40c681bf870629e20c6c22d0082038c5678c15109e201c09fc42505ce295a071c243045a15fc02080e3027e) (ReplayFast.packedGroup 6 0x2f8274fc39707e60c0cb6c83a529a25a340084be597ca284e60a8e7d142616cc058c147072e01fc058854903c5284e74693d3142616cc53fc9990eb215247de4a138afe26645128a1307ae4b7c17688f094274f4c46c8c150e5a39f4afa93d31332168c2dd8843231629fa507ca0f0cc2284a11bc397046e54ba14ac38b05293a562c0857d14153a3660a95111cfb289473e8e7f89f2275273ec98f133239e62c185a3314e16ea3a7d4f115651cb62088e7889670f5c96f82ef131107de20183e70b46079c2dd954b065a21143cf919303ee1d3c39684b318352f9e5f38ade9cf3093c96b49c99392260a6fbcdf7142138fea9c89f69c272e448f98ab092a716042c189529bef14ac5044be589f23054a7889bc97c3274c4de899b10f222b2544c0cb2f0529feb4c8a7e946705d45d849e380b64b621d2c1f1074913e660a8e3f00fe30541cb8c151c7e5db42ae80df1bee10542d984f907ea5dbc519825b1c26278cab2866d23e928ce1fa875d14661cf430586530cfd13e660a8e3f31fe1054aab871b002e2ffc2d080df151237dc2d987590f5a02642bf85bd108a1e7cd17898309f2468c4e48fbc89f32f845f2852924623e8c27c93b69c7f37dc20a8c151b7e54441f982052aae16cc3ac8e3f2f863ef271fd5570b661522709c73d0d921d026fbc415239a30526dfca25131e554c4784d59802e3b5c27e8f94930b2614a9c896a920309fc140825116c2240413f80112b8e5e2c1299313276612acae449c7a506271a40ec81d28613506330847e9a6701d4128806690d335644348dbf1a6635026a6c4732e5534b68978f2309ea43fa695d227269d305e01697a4920301ec48049df982e277a674c1ab341d240e11a962a8e03096c1f9890305aa0b6c347928f0e024aea673c28d05b5336e34894c092070f1448193b2999f0f8c2c181f6992b0e24b6d4c59a6b6316416c4c798b364d74b0a4c6da1ba13f47874b9f973e03d407b8cba95eb2bd428f4c5985aa476c8ec863727652cce14283f11665304e73e8ce6814b0294a9c494f86962a3a2dccacf0b72010462c8c128163253c0a394f3015602c4932999300e607624bcc07912f131ae34589d098c32db40f045b9959e010452b85b315a2304cb65857f0b463104934918b108626642dc4c1395a22fd652b857f2e252fbe8ff976a95a302544ea49998a6e2b124cbd5750b7d1fce03c80108ddb034c5fa45558aaa0ba417089988aab26ec1728996870b0f5c609430180fe530a14ac14729e6617c568417388060f6c2d181e70b021c842958b3125be2fbc1968843108a05d40b99193070a36ec2aa87f30dda0a541804c598e8661fa3a7c0490e9e07da40ec81d2ab9314e2f396c2812b025453c4c4587de473a187c6e7061d30de9679798982f38fc0da81af1cfd302eb48984093bf33a469581ab19b5240e11b929e812b240c04a966d15652726295897c92070254071962d124d1a0ea4c93472ebe04e42b089c8812b29e404a8a56851301ec08a4095812a10646058289093e16cc20c82890eba2b7c1748f6e85131a0c1448c148d07106460a8683093e544460b4683982a54444c78c1513be544420083d9144a0b8414180a724f2240c1bd822300fe365413b8281302e1a0a605c4190b665b2c6058095182a2a244c78ae3255a65ca61ac68b15c1302e20c85b32d9655ba544d1ab29e602c40558a88812b295c53c88f1181630d417a96690b3e02543a1883f182a54444c797c332ca50c204acc352cd2302c04a95110b3e0b9c200857f127e498204acc3505ce302c17a84190b6602542d997dd327930d66058c152a2230ce51291ad131d307e29b8a08982b038c4a04c0b91e210642d996cb05ce10642d9961c98132644513955d11e51e5601891e6854b150cd1341fb8b1e1c841ee80a7054a5364441888d0f2a45e40fd49b5aa4605244da42a58cd2029c15294d8980701e40e893b086e705f41b94bf7a48e64a43ff4be78806163c71a4bd7978a352a5eac3b527392f36004800503492f16d0488a897773ed467d81b71d1d2ee602d924311292ebe7468e770362333a5d5cd4d2f56118469e4ba5807211025ccc06303392e0e0038bd4959314d45644b659d3e3a5473c81b119a12d5e05995a28da31bf414286772eae6254a4686f70ac2524432c86cd0da25594319810705b10aee91e82ba96a715e439a9478963f243c2bc4b098b1a31b20eec54903b90a2633b8bf300fe0e5c1448bce95134dd42af855d043a086c1de80db057a2a2409249dfaab6060caaa838b13bd2b4603f81d8957319549474a758b2e1ce436886fb0dea524252fd81714bd29be3b3845494bf03049049604949b0364ab54a49861204f4a5a4a3b80fe469a51bc3e329ed1f2e1f18665014e65b43e594de94670fd4630452f8a5e6132518c411270108261fd859b29c20822510c38b17e608bcabd834785ba0a1c09d4289868e0a2437b963c94374b9caac4a038dd64d7a4f1c6c90d865f04146945a8f9f0a0c17087e90fca1f3c3ff82a325f222124efc0d700fe04ec0ec49d980fe0e449a949cf8ce61c224e5c44109c9272605a82bd16ae0604c4449c587ee5d7c05a82010f5a04e441e49b9828a080a4dad85f03b126ae05694c5332601cc0f043518eba0d424b0c94f12c1268ecb692172dfd267e5ff80df02f60604a6287ac92cb))) (q (ReplayFast.packedGroup 6 0x213c403974f15f22a521d1c52b0b3e15f404a83a307e912ce46497c52eb223521fac52b0b3e15f41fa876d080212cc47943a3812a543c8f4930f024e0264aad981f09660e8a1a8c003119e27c41a883ad2e9e29ea1d1c8bd11920e8c46a453d8dde3f52259c00302ce5fcc8cb43f58eda29621a8c00302ce233c4f88a5d05da5eda148cac5052205c47a197c3070a153404a4291852205c4a87957123d204e405582bd26ea4e5c559429182e23d0c1fa8291158e2834be1988c852305c41c283f5148e106404a80030b66543c8f48351024e02641488a0d07462a1a1fac171070a02547a1853d1bee12cc0b88f430a7a37dc2be8419070a02542d080030b66543c8f48351024e026414883f513f514f60b88385012a3d0c29e97c30a9b6644571453d8a7a10640b88385012a000c2d9950f23d20d44093809905220e8c54a453d82e20e1404a8f430a7a292c295999114a914f620c8171070a02547a185a1000616cca8791e906a2049c04c8291149615f429583f5147112cecc88a2687eb16dc42287e5101e0c8419143a385060b841ea837d0f9e221419187ff0dd61f34b089614870b5db45ff80df0aba15a40c0817b24ca4e8c4dc8010860f000c4f64237872254720b8c1711b7d08462dd88450f3e677a0b8c171158905d61be922482e315f40b88095131e5b343cf87ff108a2cc410881751565084659880950afa08dc10891a1030616742dd8529147508deab1809515f20e8a108caf9146a4acc4fa417386fa25a20b8c57d0b42263c108817102e6553cb664211931e61642d080df00fe2acc108823727ce5b3211bc003323627a2108c57d166221143cf97d7021907de001896282eb4a842d08a1528ce1e7c42297c30b6d05ce00192a114d905c60b8852b0b4249f43cf9467144905c60018a78814b1d54a2f4049979a605c91080c0803b4ecc32c4003814a305400e81710622000c2dc859f012a0124c8d894680930c4402481718afe000c058d71314ad02961888003012a27540fb80b10622000c2dc84f114ae30540b88237042205cc4e48df70a565df414a8ac3014a2a120b9c23702e20c440018a57081207dc05885b90b3e30540d385bb065a211442781752326201c183897d131a25440b98972860f0a5446592b313ed08de0b881f70622000c2dc859f09e2295c1838237277e14acbbe8bdf15850c1e74a8a9d070a237a11bc3110006295c2dc81710b3e16ecbbf884f11b2201c95988b882e30c4400185b90a620c4460a81f70422000c52b8409016216e427885b3065a05940ba8171028e50244b44211abea25fa0fbc00301623054a88857f062216e452b84f11392167c04a85bb1086462ccee41dd89e227242bf832d02ea25a2058c311000602544ea8311000616e427897c3016105c61ca81dc8163000c52b84090b061bb2024c003012a266a001ce7f182a000c331804902e20c1c11b8c150162000c00e81f7131a260c4b487012a7107de60a801d0a8607dc0b285bf0f56464ca6c898c8093000c0248c15016231041084307846e3054058801d12a108de5128171000602c460a8e790a5207dc0b296bb0b7d07de03f958082e33054058801d29e225cc0588c15000653c4500804902e207dc108c66300fe0e5c39183f5107e5abc64b86bb0d8a19cc38d83bd149a24020b8c0b1182a000ca78801d072e01fc33185a3029e150c0ef816502e2153410841f7a5d62ac2024c311182a02c4001801d29e2168c0a785b3072e01fc183872d0cc608dc20181f7009212cc2c087491c6a14a40ef81650b7e462c29e44b38806168c25987fd231616fc4c281650b06507c0ef44b3b0562b72024c403108a213c024879f2326201c0b2968b3056077c56e85290b025d34c6184b283ef168c0d389530eea16fc0b281df0a52288c0fb89508cc70e5c181824f2db25344bae801101b254da11bd9f10b46280433185bb0a52077c0b28ab1046e5362331c843108a01248c591931012198c53e953915412026552817515011cb6a789660860f3054001807f072e02c400e85a3029e150c620872d03be059418384030b7e462c3fe877530562b7429ec53d13111dd64a98774860f3054a7880b1003a310402485a333e216f211bc88323162f92024c5a3108621148c591930b7e08442038a7d1502259c40489f2800708dc60a80b1029e000c4868a13159e302418380490b022f8451147018f56464ca6c43079812100c0018a13159e3054058814f121a0c1c1cb82370b46210c422884f2316464c40395390426031438d86f90e020ef4a1386eb1b7627e4a3588d29813000c60a80b1046e168c5c88e131401284e058800314263052001c57f000601262d185bc800701240014be5842205c62038a82809321148c9879f046e53646044003846e168c4a985bd182a0e5c2d188432316000c5678e3f0606104412796d929a20dbcbae801102ca0a2cb6a820e800708dc1888c150162069c3968a23108a1e7c421918b0b4612bc4fd84070422084c4a8804902e2000a5f0ca932a72462c3fe946b11dd284eacf8599029e150c2509800921b0fcc1cb8e9f085e4ed2183c90d046f02c46df959f182a1bfc0a78397046e325c43383bd060e284c4ab992a942730540588dbf172263d441f49b7908a464ca6c89d689f30ffc4db40b19cfa30542d980b109f2284c5f284191d1a) (q (ReplayFast.packedGroup 6 0x1d76379895c83bb26243e681dd0b464a4442291930e5e26320eec7cd03ba626452b41dd8f9a258c108857f2f0a03145d084030b661d7441f81dd042225844c347cd84220e8c4a345ef84221a0c2d0899f0746210c2f788192ab60314cb6895c8577503415d448b8b4a122a3bad7f32fe916be1ea85ae8edf03746994301872e0c023b6c52917891d7e17990388eab21dc49b4749893e2b62204c40308111cd60598b328e6307bc436423b83da08ea0b9c29302e516e618885b88e5b048c18740e3834e038a380c7230e691bce3a5992c82c715840b146ed87f2610a346c1ef333519ce3928f568bb7008c2ed45ef909e201c4bb83d512ba25b417485ae8747267c04a4211944a05ce10883a30b4655440b988f08b6f07f479d4173874605cc108839900fe16da108c17304222e444c745b78b06168c2de88450f3e333cc0c812701320764a0a810c8b0347641204211842228922accc6b134d0ea61d4854d9fb20a6cc2d43a99fda37f483543a798c2078a108c99904220e9c2d188408423084457143a784220e9a052c5b301490846108950f024e47a404c8559158908461d1800304210e9e2bf8171136e0e9a108c5a30afe08420b9c17315650cb642c85ee860f10ec54d42dd8cd2296a0b9c17307520cb42a6832132e60f542bf84030b46210c427918b100e16fc109959702ca031445c89f706f66614b6d89e082e70ea4196817305ba0c1c2c086630afe168c60f85bb108a464c51193df141116062bf85a30de60c1c00192e115f2565c4fb8a1114460dec1a88a0900fe26d22a6c32d060d0ea62a6832d874615fc19685b70d1a000c33983a907ae565c57c837b11a2062c7e285808ce71a3446646678316469a2dbc32d00060b742db85a30cce47cc2bf83d70b4619cc37695970de7201441d85bc8ddb01fc1eb837b06fa078454985292a964b7c06282e112862952339c16503162ec41be8a928ccf168c8f98a768b6f0b740b88b1113a50b760b9857f00060824a6b950f23d2049c04c93dd0b6e199c2ac85a30b7a213c4038af905ba2a12333c55914d116de0b9950f23d2026409394d702e2270c2acc57f087614dc33388450b6e15644084667901e11ea331c14928724ccc01a95ea8b5f0ffcc13432d87ae05c419682ed181e2752196c8f1065a05c40b994d702924ccc2d798150afe100c0a4866729b2198c44685292915199ea6b8ae28cc75364334888328ee462c1bd8996865b16cc53f857f02e205cc4ea98152a1e47a49ee807307ae5f0c20185b3065a1dbc0b2837b0a9207822d7c09928a6274a0b4c39102d1160600188cd15f22344b6d86f2804b00943af889286a361c4598417382e60d42204c409148510a62bf998483ef44c486484771be905ce4c7817303ee03142c1978483ef263c2a68171014e07da0bec17d149105ce0b98351a8265eba0b9c17302e225d41a8857f2e2625621a8c42932e507de2bf894728264f520b9c35131360d444a881f702e665ca1a8c1710afe0d442d09a470b7915360b8899a884b519caf08a3682e705cc421442186fa28ca0b9d18b0b7e05941eb884f100e565c4a18172880b1e7c422916e87eb155421043a78b4216da1d1c17113a90d460b88946853f05840f792d0832f22fc6ce4175a59a2d0c275417182ea0a7c56781712d020d441d383a30a8612841fa92e7032d0fd62d7818525fe07b42a184a10a3e165c39193250c761c642f48473012655621d3c5a10a9a25521d1d55307450a7e51283f502e2535c2029523040a02641e98b910b3e000c2bf85810cc60bb42de9261108a212442783a707fe1f348c98789100e0a7c0808425062e0314c0e955b152d198eaf18ab48b03578c53d440587ea05c4a91809929ae05d445e947d11e6222c334990087eb10141fa859f02ea15362c18003117a27c4259d5890b7910164a883f58b3e646c4c743a392aa578c4c8435182ea23c2195cef320b613d482641fba1420a64819417583f605c40ba8a9507462aca0bac35102ea295c3988a2483f705d41a8809514ae0cac5128405050607940fd435180fe037c0ba810d0132514c512417582e20a440ba835107ea2a341d18aa687eb05c4af8829106a215fc0ba800332f62a2caad98ff2aaa060c2d080d732862924904801100f24d4c0ed837b0a521dba1a8c17502e20d4454a83a3aab655540c1838f01ae29243f9935286a32acc195859f02ea05c454a955b31fe55540c180d714924824008807926a6076c1bd85291712313c20086668523150c148417582ea2acc6228ae282eb0ffc001832b14f205d4512432b82e257c44c7432187522be2148c4a1143505c6562829102e20d4419092a12ab2616446d8a0514864c3ca848ab486430d441488171159e167c295832b012a0c842be85b70eda21144798a27101e028448a432182e22b3c8f480992a1e049c24e852b0b3e15f42db8845101e209c19084c086571274295859f0afa000c2db8845104e0cac1d1876d31aa2ad21d1c00313e2623453d432b882a07b4391950f0b3655c48f4974f07f6049c09c95c309820a2c37583d125a658545d6832a86a30a440b8800302ce0d4456795592aae6164ab180c5261e0ff404a83a32fe6108c3ff880323261e2408093df0142289a1d1c419096623ca1a8c57d052205c42cf852b093a0e8c1a8876d15c614ac2be859f0b6e) (ReplayFast.packedGroup 6 0x236c2cd950f042214ac24e996f024e13045018aae885301b429b842888fb01b423e44f98b0615f44c0442993aa23c452b806d0851127eb19949a88fb483c10843738d4a320217ac11d02bd061e1c883731892061ca9e404180da010417a82108747100c27c432988020b9c44041298b3e01b42de40c38a6e01b62d9847d0e920e8c2df8533093e30543a18683025201b41948415107e2b144c78a250ab621f40618ace8a67168c341449f8e861a0c1d1812900da0ca424f8a248653625433b8329047501b603689d4825301b40948ad080db11f42d987490e861a0c1d1883f0b7e01b42bf8533144a0bd4c4a86770dfa5f0c37b94db1956680452b45338d0614cc2d1c3a32a223052299c5bf131e55743ce918b2c02127e2df847d131e01b43a186830746028414980bf165620fc24f43a394f204a62d9812908fa1d22151d8ad2d99083e319837482533054107806d0e8604a45129669312a19dca4686eb29b6165c4c783a3158904a603688f101420a8c10785330e860c4414994db0cb6082409489990b4504a6a6d866d07f616e4b8f825b04a6191c09445a38afe55a4c598b728a670a8c2bf8533131e083c4cc806d0e8616cc3c6849114e914ce03688f10a66263a24fc57f0b4616d424f8a9a8b4701b44788533aaba1e7c4228b7289df5a64b008a82841f16ccb6582a332ae083cb5e97190545083e2d996cb09de2b3c020898f159e4a841518a2513aa160c03688f12a8e1e748c585a30e86032cb4c820f152a0594774838f14cd13bea82898f0b7e160c2e0879f108a25042998b72854701b4151966905ea1d0c34198950cee523437594db0b2e5f0c277898e8ab7167c2ad42a394ae11f451283dd0b665b2c2df874305c60a0c33594db0cb615fc05082a30fa2205423f466b986616fa2e0c5832a8e55cc48545bf80da23c22dcc599123d156e295881c8203032c0808cdf041d150e02a819c88fb1d0c335406d8e8611f4a2f806d120914c63908ae288fb2acc0368acf0b665b2c3a48743008211f44c785a10a620a4462085970a86275453c948d0eba100c51286eb014e4a343ce87a30f42462c40987e70b7e084c0b280c524d249b452b8439128661f4cbe8a948a6301b456785a10e8616ccb65847d131e1d242988a790b721b4451289990e7d14c63a185b32d9601b4567847d131e62ec562447d80823d0ca6d94d723d2275432d8ac50132168c23e449f87c615fc05381f90f46204c3d381e5093d12c6cc995030021127e39f84b10ab501b660a950500d90e8e295882c80db01b424f439f893a244421d9703103501b607189410e86517c07189410e865af4298883f00da15fc188859f09e2263cbe1839f144a1b441d18a570b822752298c6f32d7a01b44c7859f0a621d2a3aec743291a28943c687388e971d0c2cb948d144a1cfec56928c8de701b44c785830b3e13c4be1983533bd1b6e423854912610866229943300be08622fbd375043516c6099843b234a519a2a4c12d026225ba1f4d38b08a60d5602f810c80db30540368683293a1d0c242406d8e861a0ca6d92d30b361c8c0f584f10b6601b4b70993123e24e641aa83e92e6e0474b9d43558cda0d52036c0e3128201b410586830e86536c33692d309e216cc1aac5b10bed01b607189410d0601b42a489d52a1e04e4ab8809530a61d0c96994db0cb61bac54a950f024e47a404c83548a9326f4341950f027255c415e874329ae47a49ee80732a224b4c1fd960329b613c42d9955f0226152422886c710d11a0e3a185b32d9619ae07191f9086917062bf98a0870b245c406967e80db1d0c6f480e30b821d2c33592d30dd60e1403694d72a1e2b040938a3e870b19ac3a194db25a6038c1c284f10b6616c44a0866d0bed170633585c10e86536c33692d301c60e146f484f10b6616c449385f7a9ae54442fb466b8e8637a4b5e45f78c16166c0f5870924ee11cc005800f31e117063a18de9093d0e161c28c148a6f029460a44b1896249b225fca7902662b121c3c00f070d0c86142841117424f5c06c80dd2412641a100c18503b502c61748bf6814b08440589481042202c44cf80a50b062acc4ea85a30b7a2114427879f100e25949ea85c12b322a5404c812706fa24f453c41838b2e13a4c4f84e482e7633c10840b18162295c10883a3014a160cb8989d4816302c405285a10b0616f4421918b33cd02c610898cf0b66060c559832115290296108898f18d229e434185a30422263c90780a533762b12052c6830b460844052898f00fe02d408680c507ee080409393470af6483ca4e869f02e62b1c39f8843108a20644138537087602c4c378dcb097e130c2fb86250c9a1b6c411866a8d0708444c7920f293a31a434189d30b4226bccdd89c2870f0e5c09d94ca8307558c0c189d90a9228ea0eec38b2c1902c639f843b172502960ee80a501610776aed8210816308440ee8683268e31a44e2949d0af60e1c05889a9137626fcaa2993e870f077410889c517ea07741088683139a08449a3857b293a27146348683070e0f544d285a10de50e1e52b8387135917be352906683bb25cc4c481dd0bde15fc2d183d50eba1f34379993f12b51f363ae85a304225e142de80c5109e201c57c8ea3327e25aa3aec5a307aa1d7410885a32f0a16f4062884f1742201c57c896c8bdf16844a485ef2521)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c42ca8045159e16ac2a287570ba905c60228acf00821654a8694b1092501160229513008101160228a78814b16b4c9d4045808a05c43a18de902e21d0c02080450652029410a8b370b5a105410e923f30ca07248b58099073a2b8c4788a25158a169424e83ac873b2ac450099c32a6108564ea88f1152a032c10a40a5808205c43a18329073a01145a894d723d2536cc4b80990cb6022c4ea88f1014a2b121cec7432e022acc4ea8adf11e20f7c54a4329808a01040b8874306520fec27882a1073a1a1456286ef08923e7a210c44908f90e761c894890b2a151c907952310ca0e74210447d8d0a670c7cf43fb89e22ac41c882a1089261a47b943af95c62acc3a38ade814b032c0524329882216540f583fb29ae4b4ca6d860b0e1249340c3c285073905c602298d5008201140b88ab3030e0ca44788a9513aa0df459b83af14490ca65718b5113a9061e1ea832882e301040b894891566275402080450822061c57188f108fa2b149078879144911f69ef88830853462cb004421a53a2fc2202d5e3140109760f583f722fa02bc12e43e18dca1a4438b41878b2a07ac1fd94d729621d341ce867325a6273ca6d41718082061c0b887290eae2accb8089d507c20ca62d3832882e3061c0208ab315c601145a889d523d202640228b512f3e0f542d388f1084205c454743df85e6318a0c3c041008a0f7c0c387290eae1a1429e8ac487bf1044a44859529ae05242a382052a461d5c1db85d50ace139c97286110e0a476cb5941878082061c0208ae304120f7a0c3c04509e2061c8be43df808a093ca8783fb082252242ca84f103d656fc1ce848505be49349b38237270647649c88168830f1044b8891bb030d0ebe17686690142223ca6c43ab800628621a9c24f2db90d4605086650b0a11fc6388817075e1f4cbf6404580820114a898a78808b011452b41398cc2281a022c045027223c496e8a2486474e3410e8181876656fa07fc5950b5a45accad8426808b011409c8041177a52242d68c73241e5d7c00585f7018a2acc56280ff05ce23c207fc5870dde16544788a95093a16941fb8fbb084e026409383230fc61fa43f588190f1220ac24380ff08c6130209cca5711e201041a88ae3008a543c09c8311075647a4a6b83fb0e4616542d684f103d6060498795c3271a023c2bc8c790c3e12b20c0d50f027255c48f494d70e460b9c2ca94890b5a0c4427881eb18e66724057818101da11cc2fb857900ba017c25686df25a61d0c20084f10e362a5417e837d16de16bc0ea87fd06b61fb41ef835309ea415a1efd31f18fa3be21d5c5950b5a07aca6b91e92ae21d34a5892d32906536a1a8c041008a2ef4559421185d62aaa0f3c2e911d101164ea81e7265e01142d388f10422548c04c8a5701920b9c684421194ae0c44394868501922b14377964883cf079c5c88ac5008a079c5c888f106221ca434280eb0dde685471641e7937a01140f388d914824b7450041e7808a483c46c83110e521a14ce18a41019259220b9c003149d01160228a5682e30bcc6724045808a275447880c92bd904a60018aba8187000c472406da84a601a022c06d0e86517c02240a5893a16145ae8c70808b2ac4036874329b6196c052804529ae47a404c88db153e28142c283dd08fe52ec35a40a5a9ae0292036c0030b4a03ac06183ed172204a40368adb13ae2b1cc57875303ce161424e8b791dd21f843f78a9680db2e4407585a513ae29645708ac7315e03b40f38c3500d904a6a7180eb315e04a43a88e308253000c076849515ae239c9608a5081872ac407591e929ae026405280c30e9a536c32d89c1153e62bc24e858516f231c2061c0031551029607585a51382290c54f8aaf315e03b40f3868b00db12742c2996d16ea1fe2022c00329622aa2020cad9000705c402283d90b06030c60a80a500da000c0208285025221143cf874482e3030c60a874f0081030e0618a7881c7066c57a40c381860114478809f02e101164c780e312820114020806d04222cdc4ea4045808a15fc0b9432988422a52151c28508224934a48825d850a104492691e304ba51cca6782b482e7079c052806d1512032c8b783ab2f6a210c40c859f0fee13ecc3740a580da084405296688083295c0718040812b04c4096898080832504020842900da05ca020c06d014a0844b34804115660ca404a41718b0601b42029966812b01b405288f0808305c4214809500da14dc2bf82a3042259a42cf80410a560116036853711e10106214809502e20a8c0228040854715fc036853711fa226c2d084b2808b15fc03685370852025410896690b3e16f4422879f11e20a8c1a8899107be01121a8c06d042214dc2d998910a650a8e036853712ee5f242c1954f32cd01060368537008205c4214809506a224bc47e85a12ef60a8a1a8c06d0a6e23c4214806d042214dcb3480950b3e13e4036853700825f0c2dd8845131e1e7c8c6417188fa05c4214809500da14dc0208acf06a22b120b8c17108fb11f44a0452b80da10049914171885202540368537008215fc567859f0b7a213c403817107aa631c47841718afe01b429b8041159e167c2de8845104e210c40c852b15c601b429b8429012a0c448f4855b311e05c459f455b80da14dc2d9853381da125498f8faa8a5701b429b8041159e15fc55a8929153e) (q (ReplayFast.packedGroup 6 0x2f5436e86e30e264ebc9418159054613b42a7886885471724434419383264712141c6752e5107e6751808b03f207ac1fb828308fe0354151428383f258a405a8ea301160a0c0c98c668507093c208847103f264cc24a80b5075a2b3c14189412e221a1c020885f096629e426083d52b5e275cb8589d089833a8c0628ab5155e2704b7f87a9285912ce46c88cf2b5e22b224ac7432e660eba1d6c411049e07e4b148ea30116066423883f7016a0a0cb8898eb2dd2558c3ab83af075a125456a949a892b000c0fc96291d46022c0cc83f7050a07ac05a842f253a017cd0583590a4e16ac56c43ad800607e41fb8411049e58a4751808b033211c405a828312820a140f59711075a630415a83d104e609c418489df02be517456c447d9a0665347de42ad931a1d1c4c441f99d465c4423e82ad049e0f4c13d984f03f21252258c2f30f1512568ec864a890b476c38241f988fa0ab41278ea307a609ec32481f887a7022c08296f883f35c4423e82ad07e20ed4751808b049e07e495196f932be00d4018827b17da1b04a10898f128229e40968c7483f35c44a48847d07d60f4c751808b01321a1c06280df12ca0374083810501660974255942103f2263c4ea88eb0b5222c20fccab112e6000c4a0858f03f21e748c589bd285a2a9c55485ab0e260664293447d9d46022cb888285082211f423f82b501aa00cca4880bb2e0e20f223fc65b0cea02a4151447dae223a8c1278285082211f406e95d1298a0c241e891d926d6630223ec08b184e5c1495196f9244608c49b5860304f510a61429725239110962ca91ab02cd108e00380050e6a03ba20fc44921f10f7e94c91bc87bb52449d982da87af16b48bb947f171d0eb6301936a873f10fca06802f19790d1e11783f1237a0d1c9da439d87664f121bec5a5093a14b422484fe86a340d4817845d20610ca695b97b086434a8c8de42e182e201141cb95f7028e2b3c18294f32ebe02bc624999300ee0762141c1712bee0c14b284213993a0a6414d8daa83031654a51412b887642fa069d43308a64e2cbb881da816320f4086409b80822b3c04d83d701622faca44946501a635e44c78a7914ae2a5456f82e1025616bc3a1923f084a2b12095ca57050607943fe946901da114c98f844918f5034e05894652912026c1eb853101a6263c0f28a7915c6295c54a8ac505060df417e9469030102c604d812b131e02c447d8ade816352bc294854714f202c4562412b8136263c09583af13aa2f9c47a8adc825727542468ae3080604aa069c5ad247e5454cae40b18b1a12742d8409b959e000c56c8a790136034c0588ae328ca1d1ca44981f0d3e1d5c54a8a57247e0df417491bf158902c604d8ae314f2034c4c7874713aa289447680b1152a259452b40d394f2026c4c780d315c6163c39085ad2912079456f8a95091a0df417e995d158a245c0c0c7e32999034e4ea8adf091a034c52b82a1059105f66c69903002d034e2d392690892034c90f412baa565dbc04c80c5174e4c54ac340a3adfa2a1204dc181144a29e40018ad904262b3c56f898f0b1a0c844ea989914ae05f454a953911da318c3d586b10f3e203c23f8ee70146026c095432187aa52244cf923f303e2a5452b874306fa0ba4345841f103e2442109cac5159e263c09985890642275420185a733be5dcc3ce8a952316084c0628ba124d2295a190cacf133e295c98f852d073d05f60018ad90a8e05f45d0883d01ba01e4ae8832084bb531408a418180062b64a588a2482cf05c40228acf008216540b395590302555a0b3c0410b2a0114567854507ba059c25083ac82cf01040228acf0a8a16ac2ca85d52a1a0e7436486cb02ce1d0c0b8868532960fec1a8832925c2097417689ed1412288c37783de87f71a1447799bf1172237421d866921d10f7e7c78fc308ce3ee21eec041008a2b3c2a285ab0b2a1754a86817107ba198c1ce86cb0d8656fc07583b3076e0b5c980994b10d10f760b38041008a2b3c2a285ab0b2a1754a8683dd0d961d5a1eec1670082011456785450b5616542ea950d02e2198cca5839d0d8623c4194886911664c0417382ed05b227821cec3df00810d464e995e313350976201825d08450ca6cd9839c82cf059c0228acf02e20ca20b3c04123d216540b88045159e16ac2a2978103d61c8cab892570af2126ca6b88f107ba059c56289d5144a0d4456f43df8b2a011456784932a190f764e08a65153e281455783dd06a10eb6ce895ea86534c3caac42a797ae1db4bef88a882e305c41fb94ff02e2011456782a70a8a52ac63942a7808a2b3c0b89953254263241de8329054e12c2194c045159e05c4950807701d61244bd880c2854f03acb4a425d88521ff210ad56d0bd505c61fb8045159e07ac02085450b5631cc1028189042a0a140b8805f00a65d54291851f0ae20d6457a85df0c5e594c4344171842a01040228acf0b5616542a285d518e60624a8681710eae1b0c66d825d05b2019457a421580820fdc2ca8045159e16ac2a285d5040a31cca8682150d965efc153805f00a621a2153c045159e010463983f7040a16542d585450baa1d0c0b882152a1a1b2cbdf832901ca1b243428189001a45f40f59559082e628c153890f0c2e15e42538c4b089e148cb38807700cd0ca62a2948911e203acd0a8e271c3e119c71242158082) (ReplayFast.packedGroup 6 0x3f0467e934b1f391ad66c68b8c8b6b16d455746839f6e33f40d88ede8cef13a491d93f08ceb157c9e8466da5d2110a335d00f204a13f477646699e024262331c4f309ea3caa31cc593118d187e76e8cfb03523a3a30acedf03523a422fec6151e8217f479b46158c0217fc7c745f78c1a4c2a2e0d3ff2f2916fe0dd8ed88b7b2ebc2de81a9036e3b622deccf7035a33722ddc661289e131a2dcc61127e116d63458a428b670af49c645b187962c7a2d3c5612735168e9ed950c80f301cc03c810b021266f44bc45a1922e20922cfc4a103364bc4908868d09ce1784220451794e204c44bd43e5894212a40af43858b561514bf142a3a22a1abc887412b80820a8c2a2869f0b122faca3280ed070a114c28b85450a8e2b3c5628449221e495409542a38d3e0a8c2c482e9263e5194076906d17d60f94229946501da01fc82a84631a35145e34f931e8917122cc1e8d14891742ec23484632075107eba4841f209e11b4828441f88c6119483443e58a8a0802151c17b15650806ab1946517d655640c28a1b01ae4abc254801112f2080401b987527d20a8c291438582f62acc5f594650d3e03b42c4868b07ca151c2a28ac5159e114c20f84490b9e31ec63b911f0b0a1ab41c243e58b121a2c174807f17d6519434f80ed09160a441008ac524be0f92245cacf08a611246a2846d2209086628b99990af105ee34f817b262e035cba99847031e558c06d8c2528ca08641f594c509164eb41308231288a61d2245c231056d0df691e99e88433103c8c3817b06fa4a844a0931701ae5d4c06d85370b12057410c9255245e00f451282e500f6604a01ec107021200f413884350b9e068a10cc17b06fa3094a32931701ae5d4cab180db043210f42ef861104c21a7c340823886fb309434f868102f64c5c974848b144a041c30a4219984a1a7c340817b25422504a32869f01da4c5c0bd98470b124ac40848ac50a7658d42878dd905ca28920bdd317018a14dc2c4817b2dee2b3c2d2898f0f9628920bdc589262e0314567817b308e0594345837d158905ee2078219159e1d0c98b80d701b60314c238c250b12167c0bd89790a8e48240f183950b4a2b8c4d18a788b3f519434f80ed0b121a2c224841f0b9e250429a91048917164498b80d701b616b40f69563094215e42398ae50bd2179438c8b2286fb0df4418848a8b13519452b41398272282a079ccfb1b4603cc71445879e3a427c0d58ebe836b643466e81b51ced160e2c18c13037606e4666458399c63c140db8e7a84fb09f4d19455b82da05bc4d941ef8ab607bc1dc81ed107a03743c08021289200c4b3b89410aff2dec57881a9172d156e1cc855a8afb00845b083cb077202a432d82b50f05156e20683b9085914fe1e4842f067114f67bd8cfb036a3a3a29bcbbd0081051e1818045028e0fcc98e9511159e4ed4aec818b06ea09940ec45338c0e183436a401f87e20f44bc5801f016613e2298c3c70ef64ca2295cfa31a06117c7c944ff88be403227dc6610e8e100c64344f9876a58ea260c1cb180512f6228935b183912ce91a830a80030d2c36c88730e22000443d87c9252d11fe2c2843b097911c65de84248007000c5644421800623fa1d6c003142d0c2e001853e855f000c56942a3a3ba47820fcd787233d05d66c2822881bf037cb888ad503f205d415182b682eb037cb8881f908520fdc1dd9821050a46f40ba97110c5a5b3c32541759d465c44ce2824f2842123c2498965021209ec1189237107a21a41d685c30b92129426a86f109d9038675f845d1d69037e0fc9821050a46f4b888ea3049e104462d828329222ea4185924d3382038435e82af0d7205d406f8279072209ec8fd898f128229e4096808100563a2a0bac24f082207e4c1082852e220a0ca48924d01c20abc35c8279072225041bd827b00d21af435d865b07d6316c5d4830b338246f475180c502ea263c210847113a629ec201812d2d4605940b68bd50e262b32238c9410b1627542018c872d9629e42ec982d159e15041d6442187d6093c55889bd14c204b4a2c816502da2f543898aa6875b057431c854e82eb093c13c839104f647ec0ba819380f620f20bad76301010386751971103f2038415b826f075a508491b99d881c33a8cb8881f9050a46f4141949108220c2cc10924d07d60adc0c9800b001e03841d6824f2e2a6844963827f240a4e0c0ce81cd246e05d423886c3159e11fc2109867092b10ec562447f959e11fc2968ac488ff453c86f845d221511c60c9800f00163a8c07084112e2207e41419491049e684418592c7033a0adc1d6827f2e2a07349028dc0875b1b04151d2372fcd064e0fc82b704625c44141949106163a8c12782a304e21b0413992c7022a064a151c1f9056e08c42089821050a5c441419491249a0fac1858ea3049e0a8cd0892c704fe46740c9807f0212250436a92370eb211c42c885cb075911c620881f930420a14b888283292249341f58c5b0d1e1b543ac82b7246e093cb8a86e3342264245d48ea3338a56a427685c5075b641429d8535156d0a8e0fc82b704621044c1082852e220a0ca48924d07d6316c5d4830b33821a3c8de8ea3049e0e44137894105460eb436a8759275e5e6408a819317aa57e42598ace875b1b0c91b8fcd1b4e11dc7c942a3872209bc3a196cb0daa508491b848d0326))) (q (ReplayFast.packedGroup 6 0x2c2070c59100920f2c01e85c7079a0a3414584730af212842639465033e250415084a5081a53ec3a986810b9e4f4c3b792a9002201ec2de9423006204c2024c03d0e861034a7d9465098e012407085cf0b8e0394187894127a60dfc2de810905aa09a4385437f8b22067c8cc859f18a65b9ccfd430f807a173c1cc8b8481c30124a368591007a1034a7d87a301c253c42a3995d0cea13a4273856b0c221b841e8842b17090386974804928da164401e8753081a53eca3284c7033e03840078009273e1294a5a80c1076a0c3408a842d04d20b5c8ec870524e1038697484c7009251b43d1840d29f600f43a985910e864f4c070842b10e234ac41e807b022a00d4072954323be0f4418784ec81c351940cf89410d02038429e990d0d2e0dfc242d9eb151d0386a32819f128201ec41e82d505b609b49ad91d90882038223ec55b1595038607098d2878f263c7f28ae285f33f2c8a086a520c9025614094c704ed01262068049012a0374b2b810c812b012420694fb007a1d4c3408095006e04c662a8a24812b4f4c2c88049081a025409880d9004200f43a194fb107a047417c81150b9e171c072857908e617a42f0870509090be62c88049081a131c04a8131107a046c9e9802129f600f43a986810e860424072817507a210ac17c82d704da5f9c26d8dc085f34ef48ec9391048209e2098c021286e00f43a9840d05aa0b6c088810d04a64f4c2e3807b0d26056408e9576812b04f40a6883d0f59012601e8753081a53eca3284c70062025495480c1001e0364ab593d302b20e642a3807f03c247648ed80490e0a1e0a04ac40d296500f621a8399081a10cc1db8435012a00f4134810905a900f62068433076e131ca96809502ea5284a7d848d0d021e041dd83b9086a47f4a32803d033e4bc40cd800f018204343f0826b12121d24648403da9421034a7d8095091a1a044a0847d08660edc1da84350b7a17242e1813104d600f416b82d5107a6714a5a97450a9d04c623e813082eb489c22a41318b7a525430f81310f9500f63c0840d08fa10cc1db843504d600f416a41318d5a1abc750409592821e042068433098e54b423e83b7086210d4a5091fd29f6519415f80f1083221c406c8131022a030400992f1006605d4135922f05ae4cec04a85910bae159c27691df0d3e31d430f8f3b0bf6263c09682f8812b31d4342861f0a5617f479d80950d62604a04ac2bf012a0be611587b90f7a1f743be82f91d9e0f1c6764175822a21c406c80c1006661d498095428263103421a8433076e131c43887812a5a11f41da94a123fa5194078826f00f609a4082883d05ae5084098945d033e52d2098c40d08660edc16b85d912820ed421a843129f60afc20c86850a9e5404995878d1e761fb434f94910bda05d4098812d0f5104c64be813112c505d674e82f90fb21f6c91981748fb30be414b87d91b025bcc6c347ed8d023a2c62a87e9812a27b23c0c781098e103423e8433076e0ed421a9465088210fca2e819f296a20f416a82db04d23b8c8ec4781898e103423e843307760ee421a94a129f65194003807b25e200d408a810d091a52544a086810b7a17242e187e928ba13241508579338a242413587808fd3131c206807b006a045423e946525e22504a5094fb091a1a04a4a810d08624b2492a9875277a4c043c0c7810b7a1f2ca4a47818f02119476a81a91d111f8e3558f288fc356446ec87e1292a550a3f0c6b30d621f4e88690e108be358a23ec47d0fa512165d284e488fb131c206843328ca47f4218815d28ba067c1db94a129f62bb426e94970bb21a7c8ef894108fa0b6c8ec848488fb042413d93bd08f91f4e20691fd08620574a2e859108660eec1dc83b7086a1f4c3e685d70baa0a849fe87e101b20424484826b33b11f8616a82db04d24df408647d3881a47f4218815d0b2210cc1db84350ace1f4c16a82db04d2044c086848d0b8600c48ec89ca8fa7159c263840d23fa10c40ae945d28ca067c2c887d3292e1764272869f021200e44a0844123b2181c23ec8f908f91f4e2e1840d23fa10c40ae945d08660edc69584c728ca067c38d87d1802e3b5c7ca84fd159d131e2638743287d1f360ae86f128c11e2e2f18de0898f131c3e8869f0f1610341279449076e65aa3d8c7b10081131ec99898f00821034a7d8ae30fa21f34263888d22f265144a0838f2776062c53347d180820e348db8ade8f9f05740d147cda30a29e23e5cf650b9e1f2c7e386b11f7d1f2e20694fb091a173c49247c98b2601023d4c12f14d11e8e0f881ef34751e2e1c6878a8f3b01043a98ade8f1b66b4b86819c8f17104494a83b5049e0dc237bc7230ded1e0e3c197d28c4f189c9ac46db8c0208aa2a4c6db0a92257a3c1d5190072466228bca71025a145a3c0c7811ad21a9c6b647818d421ab46b7474b8e963ab475c84671d6d1dee05388b48e971d2c763845b1d651d2e230874a8edb10f491e8b128ebb0e4c19c474fac724f2a000c62900011d2e22e8eb08e9317242854745a6d217522c3d0892122117c69240e18b0e038475781ab1e19038622e80e103563c4a39fc91d11b11cd605f815d12420e6c74c8dc71176215a339c73d23ea19cccd54729a4be10fc01781de8e27422484e8467213d1bf61c493108def0ebc07246f3825e3f92368cbab2f5611b423190f48d73) (q (ReplayFast.packedGroup 6 0x1f241fc872302662e0c0a1824b0d6a2254077805f06021d0439e865b0ce217140548473022a15e415593d70dce12b4a86894102b62122180c7c9023604cc35a80ef00be550c4638bc3112a0104a58830109c5212e1cd88448603530c18093051282212663a8ed7035233d223fc52908fe04bc55e447f88fe25f2125c24b0d6b02b408a424b8266050c5c180410f9203bc5e1803f00be092c3a8945f0ea253542a7424b882e092c35a8b69008252b40ad86fc8d6b01043e4811b2a86231ca5884e3aabe192a125c7c90236550c463804129620fe41498b490e8204541588417068a550c325880f0c32092a0a1c00f001a03ba099c11b008252b4a5887c907f21c8c0f68c250b5a035c06d81150bae531405993af0286138c1de82170d6a1d0433882b10e021a3408e8341108a0e6c04d812b090225c45388133153121160ec89411242643235ac7c907f21ccc15a86130cee49dc11787088cef15bc2398125066e501a271c1ed00824f5c08f8dbc82870efc48791b88237046c42484d90285046e08d8112874f01043a884348237046c0a1c1150f920fe458d411b80821f24952811b2d5e108c94d413d8166050a08dc041027a0e9c3e492a507f2046c059835e874f0e9c08a411b80821f24952813d295a0fe408a80ad1282174c0d1856d09c605643a0800d02360ac415580ef27ae0b4413b413d827a04521afc23102872ddc5c1413d8f9221141fc8b1b016621240208b49022619d433b835f107a1cc409e814307350d7e089884507f2212405987c9008219d433b8b6d0e8219e433682ab163602b4952865b01522d24a5680ef00be0d7c0a7884286bf0104a5880ed024e0deca56894110964f5c20b835f0d0616d4c9086b50ab121263e483f90e82196c054873d0082171408a80ad1636132438048458c22045405984409087026c55944298a2e15241749a0c82af055c2144841a13e1acc81941b3835606cc0d78cd6907729c41c18aaa90631abc7b0424b9e7617fc125882da01213fc685424b9702092c5a58d2e8fb33a8c0cf876e89db129427644818fb2224463a41f58b1a12040fa45b9a53616e422048278ade12a4d028010904b01649b681932602208e8d88a56903f46c4d06481da46e1774139848a903767bc7c947e390361acc3f1481b9df21a9c77b48198c1a49fa40ad35b269e0b520bac415244e05d415083432c9915260d3854890231a443239578852f3f5c14b8daf053237b214bc29705363f9a407d0fb219e117c6a941c3a82e04b40e148098e7e2262403c6d90bb52016a3280409007024c44f47f9a3e2059a3fbc09f2cc50e961d2973c8fe71fcc35886ad1ec91fce7b786af1f8d0cee1c4833a8fdf106414895f101351fb6a5880de8fc3157c49a47cf88a2179c2f287ce8fb7251444e47d999aa3abc2358ebe8f9f114c005800d22e91f2e2de89408f5b643467481b48f47057438589408f1b15a42ea45dd8bba6184c0147818d0a1cb62ad8fac8ddf38bc02046e1af3223c223dd45708f51956239865519cd1a4e134826b26021b4233dc44130ae10fa2e8c5d10081194e33a80408bfb21749ab45dd888e600c22d846120810d4e208835287bb096c1ee45bb8b1e16ea1d0d6cd23ae0e822cfc59522d6109cb1c8053043d156e5628a7909d31bbc57144c194e22b743778abc88531bfcbcb43c7a45e147a1e2c54503b5007eae8801e86ff3dc444b8850861f0e7416a42cfa3da5cfa166c0930de107be1e282cc828f0e2c0a34097851655ac04b82d523b2476c55c41938ece4d22098c7cf1281038601e8753081a53ec1f5828523a20384159826308520b5a070c03d0e86039420684c729f600f43a983eb27a647441cc94ad0092057407081310bc6196c0548941050a0f443969769023e064c32d80a9007a16f42e285cb32fd03868e88399128202cca56804927a6057414283eb007a5194263840d056a6304137826305ae0b54ce281ef01ba20f41e8921302460382098c94128ca196c33d80a90e4e194c32893133456041439680e1ace616f2024c0e10a8200f42e285cf0e86039402491d1050a0fac2c884c7081a4f4ca1788712ba2064c06c8d2b07a25b5ccc185792a8609ac48440e18092474414283eb0b221034a7d9465098e03842d584a13306139c272833518a65b9c3b999fb07324842070c591007a1d0c0728049050a0fac3a9840d29f6519426380b10262067c9e9876f2ba20f44b6b819301c2660c8ef84e48327474414283eb318a09bc9b94131a9020122070d98310d102c66958c5880930124058942f2551012601e8049026203842e280b10516064cd1d428d96c625020c9c28b051a0f341e581930b221294a2840e1826202c497484c728ca03840cf8049051a0f1401e8113022a0b3c150830f2a86136c01a94b510790c3e974819f0ea61034a7d85dd12823b5c23e8fab1ec208163528fa882630384058840d00920edc01e875329f6519426381310226037490082cf27a619d4974819f0b221d0c15086d123be250427481270d062b7c1e386a51ec104c605892e9081a01241db842d04ea0a846e040e18162103402483b7085a0a2c1e285910a8e19d40708073098103861db82050516297c08a40b180920a2c14683cd07960edc2c8803d28ca131c2e785c708e615e425284a101c208144bc80b1179a05340ed40b18182) (ReplayFast.packedGroup 6 0x15e42ea83f90e660ae415a80ad0666501c23941438f921c8c2d883f90eda0f04ae880a90cb60ad4ad082712abe1c2459384510dba506206cc7230ace15bc2b980d909be513206cc0d9003e324206cc0d90dbe007c98084ed02861c22276c4a109a611fea19825983b61f2a0a1c7c9118e672a06cc0d700820fe406c801f0dfe537419a8333056a0adc1df810722ee0e5c37e89410b7a067c09bc515192103662b3801f00821f2439985d4803f010406b87c907f21c8c2e785c323ea196c3388679015203bc26a9277003e1c24b19828506660acc08380d881df2c3c23980930219007e3e483f901ae01042e791f50cb602a433c8c5f0b861baca5694b101e20a4c39180ed003e0efc143890f0b624eac26a927709364a2c086832f043a03bc5e18143007e017c2568545128204dc30a8cfc826f250429581371ebe33b422f8f5c826f1aac09b847f1d01007e3e483f901ae01042e791f50cb602a433c867118be170c1ac8723003e1a342768107161e531493b8749168e019c12c963289db1f241fc80d70082173c8fa865b015219c42e1872305660434199979d27ea15e200fc01f05660fa413899d8803f196c0548107161e007c10d857909aa49dc945401f8cb602a40568b0f0af2135493b854f095a1c24006838b082e007a1acc04101ae52b43e483f9260e0e9ca7d8679077e660c182835901662c3c158839929f6102c1e083bd16921d44612894109da17542d5819f0b7a0cd40ac8641801a114c64844ed96921c8c2e1857909aa49dcbf2875d0e110d661fc80d700822d241d394fb077e0c1420593070ce252c407080ed0ea23094a5682b3021a0ccc0a18b83073209c4131894102b259dc2de85c306b21504bce955f2dc667d21acc71b07d2153c3209266860b042c94440d781ae01fc020830525d2035ca5694b10f920fe403d85b906b24a9433a84e718ca1bfcb6384ed028603b49c58dc10b0709b441144ed808252b406b83590cea1f2418283f900f616e42738c650dfe5b1c37d85d90ce61ad4425873127220e6c490871286b30fe402080d700f60c1497480752ba219cc35a94ad29621f241ac84ed100a20f44258731033e4e7c490858323ea42a490c862d1081160e25287c900821c8c2e29533055513b606b83050dda0104a5880ed109e0fe403d85b900ea1ad43e488490e66160c27694c5108a0aca427c6b501ae0fe415a884584e62112424c041296203b435a8fab31ca3d82376c0d700ea01ec3e4804107f21c8c1428287253212942d885c50b5a47d407793ab02210d6602080d70d6a52c413a8359050a03b4422435981ae09a403a826f008252c413a830525d24e2cae88673295a1f241fc8723056a0acc3388b0f07a6531425285790b8a20fcb8f839b17420d64b9c467380820c1497480d7296203843a88b49074e53ec07685a70dea09d41df840b0dda1c6c9c582690c810c1642486b5108a0fe402094b1295a035c35a89410f9219cc2e985ab10921db442592a500f6231c8f0827504da213c1ba938327160c12427c19f0e16295c0ad81432361212e422827304da2ddc1e982d890930104a5880d70ce61f242e985ab0bb2476403a92db27223702339c04101ae52c43e487230a9e16ac339884901da01ec03a95d1107a1a342549576907b531441e81108ce701042d580d729621f241fc8723118e09cc325807b00ea1794346867290931ad4422cfa734423d8235ac04129622b7a33bc07f128119cea628c308b0701042e2865b01521c8c26686f10e022c3c271c0930221108ec10827300f601d41599299121e1a3426a854e870f1c0415c4305931e0c140978ac4860b3ad475e845b1d5d0c060ae97e50b6246f2155d8210f920fe4391800f094a2d4a121c98f15662b3c4ea8a790b1a090a12ed31f14ad04ee2c18d27035a06c466941338dea565208dc11b02660ba45174133945662644d4411b87062aca06ec1b108d23c3206dd2e90081035e06b87c902360a9c46380412962036c318864a81b7046c64880d781ae044a06cd84f2d3d035e02094ad0f92035c07080d901ba462400880db2a1a0e1c42140db8276035c06e80d900820384402811b00221cc406d839b124221140cf850f0b0d036e06b80dd01b2004409980db0f921c8c12e868d0a9d097606b828507f219c45db413b8266036c06b80dd2ba203641428805008252b43e483f90e4604ec0ae84232b8e00448ce97e50af211cc32893f10cee0ad209dc13301b6035c06e80d902360104a5694b10f921c8ca86813b022a01c40599543053e231c4f5864a8267036c06b80dd2ba201041fc80e1050a20143e485670b5617148fa873d022a5314158873102664f5c168825d024a0aac0ea8276855745fc13b425d833e073c13b413387f20ef4182867281b7035c06e80d900820384402811b29621f241fc85470a820a84aa188c70c96179431684732e22067c06d85c50e7a20fc26e884a81b7574408d87c90e46135437884ed04b9035e08d804129621f2439181330a8e15040389543118e192c2f280db00b62ee42d680d7042e045423991b92989036e3e4811b2a86231c02081332962192c2f2872301b6574415585ad01ae087408a8473077a531437894b48557151c4a085410555036e02081332962151c4a0854101b60aae0768fab1dae092e2ac816d324104ce08d8041295a)))) (q (q (ReplayFast.packedGroup 6 0x7c03f8941028601cc08483592962048c14280ed01b209d413495b5236214d452540d981da160c06c41238082035c00f83f900fe042c0a1894100e60d64159830504e60366ada8f710a6a24cc06c411d803e01fc1fc87c90082035c08e85c70e7a01b400f8143021652b4a58815d066e2ddc076825d1f6e3e3422d8f9c823b007c036802b008252b43e485d5023a055c0ad411d81ae007c08598210f920fe4391800f023a2d4a03cc02b060101ce00f806d0056035c084810b008252b43e487230b5601e4180802b00e60714413851e80f3010406b801f0f9216ac2ea83f90286042ccc595190556678a036c04101ae007c1fc81430212042c1ac94b100da055c4a080790246060c0d980ed0b6a3eda091c53b153501e602080d7003e01b41fc8109021652c409f8079100a45dc1df82b3157a291c174881c80f3010406b801f0f9201e42d583f90212042c39181b3024601ec03a826f104e16c415941b382ae010406b801f0f9201e42d5810902160fe439181b2827f010406b81571282007c3e480790b560fe40a1810902161c8c29d8183027e06ce5d091c911c258fc338868c830745dc1df82b304e656d209fc041003e055c4a0853b07f2050c09182752b69048e02080d702ae250400f87c900f216ac2ea810b304204241ac87230e16015403d9981104e048c28e836906d64f5a03cc01f00fe04fc02080d71282007c3e480790baa159c1fc870b060a01ec03a9a22827f010406b8941003e1f2403c85d50b5a0fe439e806d02860424a568131033e047c37e8183077e04fc13a826d271e0dc209fc74b027e14d4ada41838dfa035c00f810917420fe403680410286042c1ac94ad29620acc13985dd08521d2a03cc04101ae007c0859821021252c42e38079030645dc1ce841315be04ac09895ab02421c020c1c01f00aa010406b85c70216608408487c907f21c8c0ab813125de003c0908123070d055e03f801e824716c4090929880f3007c33b80d7003e042c03c8157056d01e600f804101ae069c03c800f296252b403681090b8e0fe40a1810b30421ccc3809405024606cc5bb80ed0e1609d4134881f0e9501e602094ad01ae007c03681a70b8e0fe408580790e66060c1de83bf056606ce137833d0f45060e02080d70b8e007c08587c907f21c8c0c185b102ae0aca0c1c06d0082035c2e380790e6619e4a5894ad003e0d641fc81430216608408484ad0bce476c373864b240e2dfc2ee874b068210a203cc0d7003e042cc1080410f920fe439193f10572243ca8d85b080db010406b801f07f2050c084810b0f9201b427584e727e661f4399856f00f20adc4a0813102af09bc3854143805e16e2098c0552c6246a40ce406da3ea17545aa93a6803f01b400f84bd0f920fe400f81310276627c648413b83c6068c4a04137827606cc0da413180da007c02080d70f920fe439185cf0b8647d439e865b0ce202a4077857909aa49dc94584ad023a07643d6894080db007c02080d7295a1f241fc87230b5601b42e785450a8247d439e89410cb619c4054868d01de1d243d6922902b602cc30a82b3077e36f2036c0410b56007ca5887c907f21c8c03684a1030616c423f9983255614748f0886880db1f2402083f90eda16aca58872300da003c006868d2d1e17842f28ae50c9621a2036c0410b561f242ea806d003e0104a5683f9128204c40d1815b016600dc5ab87332b9901b602085ab0f9217541fc801f295a52c410081e30c2a05844d59980803f010406b94ad29621f241fc8723003e1d0439e865b0ce219e42e385cf015203bc2bc806d0eda02b409e81370402050c0ed8515031221a4a62810d04e20d7c61841438c2a0e5c0b041378b9e02b409e85c7295a25040ab815b028602cc30a82b3077e04dc10e4157826e16f209ed793066502b608e812104b101b602080d707f21f2400f873d0b8e1d0432d80a90e4619c407785790b9e19e41ac94ad0f0612942519633027a660c275806d02860acc08394c5015a20143b387d882870cc4a1140adb30652b40598159064e02b4a198c90815b16cc1c4841680db660c056865b0152053c0a681c7241216cc036413d8f920fe400f87410082035c39e85c70cb602a4391867101de15e425196330cf21e0c2e78359295a52c414293ab055204341f481432536055c09e8257128204ac04d8aaa84af03b40d3839b04ae13b4c90853533721622276cfb719fa118c7ce41438b9e324206cc5351545007e1ac804101ae1f241fc8723003e036423f81430dea1bfc27685ab0b5a171c8fa852b050a4eac154810d07d204f42dc8c908a5716b42d5998309ce1854320852a8c2b00dc09e87948a5716accc180ad0b5a15b4a568159002201b6036930107d260943b4406d838e0e443b7806c815b002c0568453056609c443444ed81b211fc0a186ff003e0104a5687c907f21c8c2d8998309ce13b432d86710e6602a4a31857908e6001c007815889db03643e4801f08fe050c02083f90e4616c4cc184e70dfe0d64a5682b9056a09c405680b310d213b4229800d10860562276c4ed0bca113c346801089db115400699fb02b2199cb73447f8082035c3e483f90e4619e430991f5056a171c2d841438f9201041fc876d003e52c40a185ab0666557c19a847f19210cce325845110d1050e3e4804101b2007c39185b10286) (q (ReplayFast.packedGroup 6 0x21cc6780a305c60bac50e40a394a60bc44f040878082028cc678087016104d626082f3338502c655982f315bd028e052807d082a555ca44833d010e02148e694fb0732517ca7f83b70162263c05185470b9e1a147d684c114f20bc42748a0881471c6c00b8acf03c6028c56f814d24c60bc47d786a514122b8c1d089ec814712f401c9960810f010420a85ad043a555c0528b9529120cf40f6984b00fa021414294b10cde08c4559898f07ae021c09a80a31b4a326425e86c92f21028e3a18ae314f2322c05141358a8e07242e78351097e1202043c4152912612c55981ed0cde52c491f8ae314f22a5463f8ac4810b08fc559403fb0aa366a00ac499304a13c424c81fd27d218943188f3308aa4fbc002803f04525f3400a8d0f15fe2bec68c8cc519c2009c0b98cd116ca12dc08b830b106a20cc3c787630f264cfc09a8085010e05e40bb847506260c6ccb384070f4905ce00a863108aa0014be68d0f0c024c0468393ef19c2346400693e902e607fc68f829d1a3a0cd432581610d0a1b2ca6d41ff9a0e33148f086c11a360b64163843b148d05ce00a863108aa0014be68d0f0c024c0468393ef19c234645808afd001617843028d1d096a05cc239829d1a3e198c99281a703fe5ad214ec4b5069e18a436c8f7f10ea21bc32f885282e73464b678cb7053a282200ac63108aa0014be6930127de13c49f4846920863bc46108e390bf606c40b985e10c0a411c25c8e9b0cc6372495f87b70029198e28985190c621154006800b08e650a41cb894082e73fec71c91e10d820b648228663058e37240b98913091a0e641cb8167184d17ee00c90431de23fec82485fb069e18a47b687c10f8a48cc41c822b1efe1c4418890470dae4c32114c4990c4a33b43188455000a002c9f78f33132a11a400c84af09e2410c77885fb036225041859439106a48cc95f82290f8e37220fecf330c4a19c40fe82b7144919c69fd86688c4b1264318860310aa192c36298250cd246d431246699a2611a481e46258c4a0d0c3344625995a48f224cc6711ebe118c22d8d0f0c0e4fec65b86250d8e48f494d8b0526c6192c8b88d1f275a13cc00f84991646260c04f88e28c4b3d7c231867108b6343c9fd8f331a320adc231845b1a1e4fec65b829d0c0e2df468d86250ce6287432586331a0e4afc02887b50d321a2c124467396fa346c1d593fb196e181c365848d088222fc0038005090661940738cc48ce3344c231904c8cd35e6c08780c28cc700543bc877724661a6495f804b20fd1906135813a8117022c94e999d01d1189e01784410c43177c9a446158fc261aa2fec0eb01d2016cc234129887604a22dacf6d069e4c822d9d38b00e2044a2d8c1a7051a2b322d1cd512266119487c45979e0e165c84984fd2159165e27a86688b1767ec22a43f599de3ddc0d88ed082af0fd40ab45898b2a0114a498ace8b070e7490345618baa1b0c2e943f587ea3c9c8ae45558ea2523a2a4d3db292514fe6ba9892897b12f47cc8fb308b63e22295cf8508ce3e92276cfbd1f26119c7e344d58c9a093225ec4bd08c2119c7c144bda1aa3e5a23fd49308e3157c9ed945530d510a67128e2108b6387a211c09f019603f43c2878723161e7c17dc2fb2b491066017843f082f1644658437f8b5619d457b837e87f315843c643f589ea13cc79743dfa07e118481d418398da42e2080c5a9020104fe0c1813e87af489c40a43878c4217f21bfc5450b450df635f990e86d7054c1eb4347872e0d1a1b4c549108d0d7e06594a8852b529c3fc4147852a051a1acc58b1a810d46a06837c8137106404d428981660a22099c5970265012e0258626867b03c4238433781e21092199c3bb0a7d0c16303927e82f705ec02043018b12010215cc7c92fed0aae049890885534e2cc1282a6850f122c92a841e84af5004aa14243a5fa1284d0942018aaa0fd44d041b5a3ea340439c41b380b654a20c1c6631e4a13f48a6417d82fa61b20abd121220e3c6429184f7159d050e4a0854724a904fe78b910109ee4442036c06d11d1048e2d5874481b310cc20680ea8113267404440d78c7e01942d5845880f30ac433f407391b20e0c466406d8d16232200fc0d7003e0424412801f00fe0fe43e480d7008201b42e7873d0b86007c08594ad0e4601cc26e807880e7010406b806d01b215042e7883f128201cc1ac94ad0485036639183f90f92010406b801f021601b42e7873d23ea19c406c812306f6686a091c5c30a9e1a34085842306fe0c14143811d80f61d9206cc72307f21f2402094b101ae007c085806d0b86173c39e91f50ce2108c33c810901b20a1415982650e3e0b6206cc06d023a010406b89410f920fe42e7873d003e050c1ac94ad2962036208ec3f90f92035c02085c3003e1c8c1828287121e153c03d8075343d0366076811d024603641a8412381da3f0407685b507063f1c47c8a70823b03b41bf811d0b6a0e0c53888f931f104767488fd111f2145a039c7c907f2035c020806d0b9e47d4338873d0b86007c085982102120d64391917704360efc20981cd05660c1413991bd00e61504490837e81b33a9485790b10d56145a039c1312b563532036c0d7003e0424085804100da01cc06c85ad22ee104c43040d9803e01d406b801f00da047403993830056042c06c939f07bd036602080d707f2) (ReplayFast.packedGroup 6 0x43aa312ce7322ce120c88c46018c02356c69a84671ac5180630090d708da4382300c46b08d245222fdd25f0be717cc6a18d5b08b634d22f9c5c121ae118c85e45c188d2117c8814599893243822bbcf3b0fae009c697452b86d20574ce18ea8814f029c500449588ca33d222bc72f14450b76558866105ba27fa19ed3fd0cf6115a07cc0f919e90c8667b846119e5064689790d308d2355a094c04109d225040c885910f920c842e4833d0712125433e83e104e604a419f8be90a5512561c4850d0a1e016499a808127d600b41d993b4867b0cf447843218082164424a804109d225040c885910f920c8425e88f100de0a74b98934907125e1c481429d99f20a7467b4321808213a44a081910b2215dc478806f06422b1224ac3892fa106460208591078e172427b8f850082164424a412989d201042c881290f9215742af826d2cf60e2413981910a4e2fa49f043c7808216441e3843d281a19f4be885df021a0d0c0a343c7808246143e483c7097e1d0c2ec848d075d0f1e02084e912821644094855d0abe15dc1c481a30b320464b5a83c68b3315dc02084e912821644094855d0abe068cb5a815b006248bc08a986b0a3a123438a836d123515de27480410b2204a43e4855d0abe11c49a581910a3a051cb3d8be92d4d14ae9da83b304da492a27bd40d0cfa0452274c0410a8a062c1c5847103c112fe27685cd0a563e9a25acd9f1b32119c6d041478aba157c25a41298b3216543e49185028e1d542a98303097e04a43ac96cb21bd12fe1f9944d24be5e3a25ad2a70a39070629a806f03811266233845b2219120604c9760889b412c82c845f1a410f867ca8f8508ba3e9a1efcd5708be43fa1d0c3df08ba119c827438787664cc210ad4cf04290d4e20882852cad0d2603784491a7d0d1e1a3834909ee13f472943499746383a1a3ce571cd613d470a433d80de33d219ac53326590ca645d8b38864310ec678431ba7d21b0416c42e38a760b8a189d28726710c3e69b84671ac90b8e21d8d30853b119c678429196ee0ecc90342579fb60a14187423f847e392c729845d1cc908fe11f8e4708ce395211fc45b08c2393211bc237047e11a4231846d1c8e48bc726423f9c9611ac22f8e65245e394a11bd3fb265a177c22a82371cca1194729423788c611b472a42299b5237ec6f5845b1bc508466ef8df508ce37ca05cc04130960844020839923a246dc05c8ade83bb4664bf0876a81730bc451240b1a3b2110a012c041004a02c421a87510b9e46dc078854715be0bac52b91d129fe4f4c0ee81d301725e620eec1dd27a6084652b82eb15bd07763428adf05e23eb47ba8e8b063227b2058c399004901160228ace810b0e641088b9c807f434487e845f1aa900960588041066e151c01280f1007e07742e786c70d8207f404294b12bba1a1411b808384d6020a0eec0f12f620cdcbcc808732bd020e1388b34807f020c0208545159e151c01281dd039e00fc15081fc81f33e9c2358f84807f676411480f9281a00fa114d9d919e6337427e80172b6e10f2041c0410a8a151c01283910106077613f828126b65004cec40838162010419b8025010e077404182570082009405881dd0a8e52c434280870106191c1c880f10a8a2b3c11485cf01d630647b599c3047e5c22114c0f101d65ec2041c6490722093c13b80830fda0902041c0f10066020a0eec647072203c42a28337010e077412b82291872093c0e4933d04ee219ca728bf10d8230da12bc0f1017e03acbb341dd8c92191c5d480f116d207741a38a2104aa1b1c194421185024d6c12b40c7806a4a8a05dce2108ca389a041d7632ecd0136014802d09f10096020807d00ee075c0e681d301e2151c2a28337159e084414885c90b9e170c14e8aef018e009407a8e1d1c62106ccf2402585c609b49c482731e9a3a2476a8f731b363ce402681170176020c01242e385c6369c6cd8d971b424d6c35985f31b260e1c6c442e381765c1404782e326b65e54496857685c73dcc7d1841b060d031e57780f108ba0b8c07a80c71b423b6c5e880bb2e0a13f40479955002d031e07a80f104da09cc0638d891d9a3b2c05f82931ae5031e22684fd002e4d8c0638f7b1e92617479a40c781ea03c418980c71d1e617474040c7822e031a189cf451e7e3644798841b0d6202fc1498348818f03c401288930106031c3da96f90d32503c6c942e388ba382c7038e1d1c4e09b41398e191c2e213434d8892853b01dc10882910b8617242a28acf066e151c03e81cd01e22bbc33e8bc11c3e3b4c07a8d9901765c1404785790b8253acc424291839a084476b927301e2151456783370a8e01f403b81d703a6114c33e80bb01063e542268f751d163e1408b845d004a3e9c1398f3a847f106c2248f72842302c404381d700ee01f42a3833717f603c4073828b0422173c04294b106421a1411bcab30ab63df420d8fd484530d4c11b83e119250846078808529620c843c041ff83fe0bb417389dc83ff27f41718a3c810f0104051984b010e07f652b82e71565028e04380a302ed05e667b80f91b3d05dec658211148105362d681ed0a8a555c0c295592d225c841d983bf078605341cb817302c2076c455928882e71644250949f100615e20a6d55707860efcaac81850a8a16b4baa8ff903c200440458093237a11c4148829e8147))) (q (ReplayFast.packedGroup 6 0x3cec00a82750c0e15dc301806b195e1ed434c803f128101ae2a890ca807f005413582750c0e1924110864904ea181c00a826b00d60e8c5ac822d25860afc12482450c520d1418e803e874713fc804431d8bc62d648e9822d8dae4332110cd2f1a7a342c07b940f03cf0afc9614177802a181c30186050c9205dc3018221178e079a110d8c1168a28920bbc1771f59079e2f085df045905de0ea84d70aa63ea42e585931f621ac439586e7157d00567b0817704ea182400a8f6282ef08841e183c10c9217840f385df08aa0c74002800d25c6609499393e904ea010460c81770ee62d1c9c68393160e1cbc0b083a2844319242f081e70bbe115418e8005001a609428492e3264e4fa413a8221249e010460c81770ee60e4c219872f02c20ee41dd8b47160e0e8e0868941315e382218ed3e904d6498c16c41e783ce192413a80410b9e181c22686032586124ca4a8f690d463d9a0f3c60704ea01042e7844d0b9257f4135864903ce0ebcc06947083cf192493141778c92079c2e7817683cf4c9c13586030c0a19242f6905f20c63bcc971906524c63ff477a84d520c105de3018605274a0ebc7b7413582ee23640f388c4816b000c13582750c12180c32484931e7602d414998c1187e2c343da8699026a0c741d1926301ed0e8e2f085df304a11542d5800b08e64ffc2e9431d8c0e17842ef866920b6344c22f904d045b609422a8d7b27fd04d6324827504d6000c05a86392d9e124c2ef85950b22309c22a98110c92000c24986050c0e09d42ef96cf184e115440786091e760a4c58687b50d3209ac30180f7258603541f88387337e47bc09a40f781ee34f468593cf1aa103de22f86d716b2403205ac60909263cec21d86070c0618142ef80b508ee03dc98398e127e202fc1d983b723b2373416b850081ef11dc249843b116e03dc21080bf045a0a64c08422d916e124c09c9519159e0114224894100de34f207bc34308aa5ac4bcd40b5a0be353c2a8982506861154a8c8e5f2d6203dc2db88b4800709d430186050bbe1c4400182b9016a0c741d1822d0b810e8e1c986050c060ae432485df07e2035496183af228617bc2fd431d80060e4c3028603057219243ab40b58082000c1c986050c060ae43888649063a11d423b87570c92180c304860505720e4c33083af071209ac1bd91d9045a30ecb6783f1016a03540838ca922ee0e8c4ad431d8082000c32483930dee181430182b904ea144c1d7831c8a2709d437d431d8c062f4c30385e10bbe197c6b6982508aa11a4005915508e62d1a001c0410c12144c79d80030e2210ec13a86070c0618142d595190cba154440784770cc219942108683063a00c434a8a0b016a05740b08545038e599a34ac01f16e24fc2341ca6b003e279a18ec6f5063a117c66a465d8a2609d42ef870a8a27000c13a86030c9217842ef868327d219745e98695091e11549f7800b08e6144c38e86fb8b9e1bea397c39932a251b238ec71d07860eec38fc4330ded1c762d58bd3168e53e2289c5ab25c6144c389986312751c4e3a185cd2fb51a5630182750c926304b6780b5091e180c5e986070c0a17842ef951908aa4fbc5839771168e187c0ed89408cbb09d43418695000619743884695a7d2177c00f98e112761152341c0030e2210ec13582750c0e180c30286490b6219943418041003e4c1c9f880492a3227f41d983b723b20a1c17482d713b91a0e38880030b62197633086070c0a1974a8c99a087472ac41d1944a8cbb192424745b184ea181c3018670809301042e793a480071c4413582750c06181432485df000601049d285b10bf6173c22880488bf709d42e0c8a70aa116c62ef85e30e2e638400f860708ee199432e85b10b8200fc6fc981711211706302860300824e9430485df0b9e11448ec85c10d4a005483845c1a2b2116c88e45b18c0a180c02093a50c12181c2ef85b10d4a17042fd8f3b0b9e11448ec8fef08b63fa22fdc6290082177c2f68b0d0f6a1a647b687610db217ec2e7845123b2455c22d911a8bf73c84c02880e8b83177c22891d90e3d16c602085df1e662c343da85b11ffa341c2e7846908be114480745b18d32177c2f686291eda1d8436c90631df634742e7980508d2117c88340038e22181c301864900060ebc3ab85b10b7b198457145b184ea609432f4551a1ee117c6a74421997a117c6f3438d99ea117c7ca40498b82350c22d8d5a80071c44324817b07320e344a0819f009215440018421091e3c6a024c3990e2205ec1c6819f128209ac13a86090c0e180c3028649304a16c407080490a9e16f413e85fa8b63178c2ef871d0bc217b434a85b10e26203a2d8c6710cc216c461a8a568b631a0c2e785b11e5a1ac477c471f9a1a117c80847139e760be436c8fa90cca197458687b50ec218a4311901a8e23192456f470b8686044a0e0c16f03810ab615689708e130f842e784bc89c32e9427086ff8bbe5d9400584548df73ed467d846d08d2118c7df8f8b132a3e6a37aceb5063a43ea376d0891a4a11ac84f46e788763e1236bc45f21f11ad6a42937b2866472a33fcbcb177e11a414e45fba4be21a458285fa8cf3436485f84631a6d19de91e86758e66510a339c6730cea11842328d5a8ceb350c23691028ce7358c8a48463221919c667d8f8b08be3e6a331c45f1f45197e6b6911908be) (q (ReplayFast.packedGroup 6 0x429a100c3171f5903763048f3b0006181c301860504021f0491980dd20790806001860703f740cc81e8ffd209a116c028884d0efe416c94b8ef3068a419428895b683d3182405a8f3b0006181c30186050c92177c2f68277269207ec07891d903d20afc77a80eb0146302a0f4c29903d21ed434c82012006503c848420181e20a640f487b50d320804a0790b721f643e418b804b0d4a11dc7288a711bce2f3c4ab420181e2402480e900d2036116c18b84830d4a40547198a71004a240cc2041fb8bda18143018607000602d43048f3b053207a43dc87dd0f6a1a642ef8277269219248ec9a2505ee1a9487c940f203507a606e8227027360fc844411b857e4b0c89d411787be434a06ec027161a07ec9f69063053244f2061c6a5223e40b47fb90ef30ba39d205ac0190c92124a036c6a522b6447c22d90ee80871a947e8403fa096416422d907280330064061860702165fc401f80c302165b3c03f80190006182430386030c0a192402183a7075a0e9c2e79495128231543529263016a3eda021c03f0e86030c08596cf00ea01fc08480190bbe4d2413686090c0e180c30286490082173c021894118aa01b415c98e127e225441c39263040210242148f550eb62c244ed406d9282173c0369947016b14ec29a8497027101b6044894108ee10ec09c951909d6283c962853502da363a01fc0410186000c21a810b2d9e042400c85df269209b421086090c0e180c30286490bda4e9401f806d016a037408b872b18a2288a08bc4771bad037606e8117023611dc6dc411b862e0a6411387b508ee112c34c8dc503d235fa08bd0071fbe617472240dd8e561ac45588a1f0836582205ac4771b3501b603f8941274a10d40858f5d00da43148439869268501b60368299053636b2036c449141e546409c8a1d0a76088201fcc9f007e43c48609047211a045c20d900b00a22c0c06e90ec807f11dc6e18d7d1bde3754c2e8db68033177c061934904da108430486030c0a010400c91172102500c7f9902908b6454c2e79169016a04240858e712c8a381200cc6490c06181c0018421018609b42ef9349008200fc08d84350b9e0064931806d0373454488a845b21cd046e3028b4904da000c30486070c060424085807f086a5b3c109943712821d0c2e78c551ece11d44a881b91fca288a01fc6490c0a180c30386090006030c13685df2692010415782b9274a18e42e7803f09aa1404084810b00fe010c1098941023620ea157c6030c0e000c21080c30bbe4d2402082af0586425c845845b2156173c05a90b285870abc32486030842030c13680410eae02d41d1902b21060afc16192c322cd1356821905308b641aa1d1c6030c0e182421080c304da177c9a48041016a40ac87591191fea0e8ca0742af8c0a180c30386090006030c13685df26920104084810b00fe5b3c4a082af0b9e31547b384750a7614d45048497aa32284223ad0d71fda440c7338d7320450abe7e68c5513262802109d005212e422c7ee90371c86084c6b940c38c92030c2474221b292045e35898672686411a061c0c30b9e0abc9808607022e08843318d02844314a4ca441178c92030c2e78003086a18143018049075d030e15793010c0e180c30286490186045c9d282210be61cac56e8607055e4c0408b82210c921ac435191d9075508861228220822f0abc9808116855f000c32482ae816b192447484750e8e02d446c44758c0618149d288ee88431924c2241178e86181c3f88cf73292117c7cb40c3822e030a1d5d055208a116c83643a3804e58da18ec1cd25de4f92157c5df12350916122846308d24312122cd4908b634ea08bc1171a72116c6a342219a0665240f3c45f2215045e23184692181030e86d910708be357a05ac0030869010e98b821f27e21d5a01fd2630eae4fc41d991c6803310342169263238d005631486d90b69000e05a800327d200543038019092e0064001801504d6182430386030c9217847c58f371e960a646418bfd1f19006613a860719e1000e0018607016a3e0a001c60704ea02d467885b108c6010c3038003016a651c00a8649055e1a943038609000602d401f801924c63f8200cc2af0c0e006414c8caf0f6a1a64a078b1905d6030c70f81072d9e0eaa021c041016a09d43038cf11f06180c30380b500863e2a06ec62b00a2079c94240438c0618149d280b50c12181c79b86490c0a181c00a80b5007e006414c8caf0f6a1a64a078b5916320afc06e81170d621cac0214117a58643ba06ed2c321d9010e00180150c12181c3018649143e5b3ca3a8aad0a72041c70f403f84d63d2a001c6490c0e09d413580150c123cec00185770c0601ac65787b50d3202d46979009216e2d64a0781e72199000e001803f0c123cec00a826b04ea181c30186050bda4c9c05a90cb1a5e40248678eaf1e1a0a6408b96d1008606a43c890d1004a12bc286854e816b02d402040038c1209d430385771e76005413586030c92178c0bb80dd0442353c00180b5055e030c3528d5128425ec2110c0dd02ee11a480a9127195e1ed434c8b592252508472d8f9103d20d1431491d3225903760bb90c7219634bc8048caf0f6a1ef434c877d16b24334a108e4903d250ac31490d1240a03720bbc177218e34bc23190b682ef05dc234845f21e505de69e845b1a9500fe0ea81770c12) (ReplayFast.packedGroup 6 0xcbe02094ad02e202bc1cd89212962217c0b1cacf11e2067c5598adf051a0bcc7774133808252b40b8816b015e0e6c49083f7296216540998277040e026415894db0e86173c47887bf018a2acc2588ade8267010419794ad02e205ac057839b124225041fb872310be16540f5840b0b560f5c463962904ee0e2c2228b23094218bc2bc87192dce058c099886b27e2066c0058700888b01042d594ad02e20fdc95e957d05625854b7199d4871701042d5838b026e527c0af440b959e067c38d859687af01042d58723295a05c42ca81eb10d2111459198390432002c90d4359801a5cda197c041295a05c40b580af07362484a58832f07ae649c1ac43d780820cbca56817107362484a58863106b3124c376432f80820fdc22291710b7105ae02080df0e6252b40b88ea3326e5cdc02087312c523a8cb8883f729621c8c0f58285082249340b583d723760dd41ac9201008252c41fb94ad00a6124c197435984e218b424f432f808216e4aa141bd865e13a20b5c0410b5615040b940afb266010442f89d500820d6420591d1294252b40b8837b0e861034a7d9437013251b40938941324a0a140579281018a06f40b5990b14b905ae0b58a912dfe5a1407e41bd94f605ac54b40af808250dc05791d1081a51b41fb828504d2123c579922a82d705ac17e81bd2dbe1e5a1acc041081a53eca5688ef008252b44668041295a52843a1992511d250dc04c96ff1116204c1ac45558c6e151622a835580b20d52289c1d504fd140631888a689f7218c44844f9af9a13ae03d84ea84ab0a0413d839b049e095495c4159a456056401b803109f113a666e8c5707e91246020840b80de250407880450b2a54342c4875330890cbe03483f5035e16fa125c04123d20f1ca6d8b0f0a6e03c41f68433081a03ac20583fd086a59942cd873d2a1e182c2c48941065e1374b9e920304950cbe1e380f10b1214dc1f6843308160cbc8f497e30b562b3c0cf96b10e36114c0be432f878e536c2cd83ed0e7a182c07885370082623ca1b946d02e22504c9180af086a53ecb3283fd081617f45878555049703b41bd812703d614a49e1832f24ee16742e185ab159e5ec413a849104962e2c2ac449195be0a343f18f2c891f58a41288010878f1d44020438fa4ae142a1c5c4a930d50a7e83c906f08ce411a14ac38f0ead059e89a90cf08ce44aa0a3c041028e1d0c0728513031616ac2a285cd09f60f1c1c895f318de527cc35802b071615bc14f8167052a636ca06849109790f1e2a28666828f144c0c58147074e124424785ab0a8a5174c3194930a9211fc1e2925f078e1c54bb8850089230e44001820e891f144c0a383a7091d051e289814728ba12420a3c18b0b3201042a28589292615241e281e1028e13a438a977108a916660c58407880e01022c9d0db220e11748a5455386c657fa289c5130aa31514020420f8a1a083c325452da68a0762289c66703160dfe1bf804086330c6453c450d80064782280c45510d113ee2a2818b14750e2e0949493025254341c5807f09250e2e094838b031657cc2a2950d0d961ca438444eb806a0452263c2b71171101e2a2847e841b1404065850d09f62504280806f041a154407e87852316101c2638512880f101cac2420d89d60834296840b29f6143427d89410a0201bc105855101fa1e143c3918b0f3e154c5d3926914b1154ecee895c8aa313ac106852d08160e9c28696f5117d083628684eb09f62504280806f074e101c0b5820d0f561ebc3cf878901fa60dc29cd4b1117d14b628684fb128214040378513884625b2286c4eb09f62504280806f0ea6082c1d383ed286e51b4c9291b70866049c075837b07fa102c2868cc32d4664640b5816d07266544a2e8a8c8a1b082cd0a45098a6a14ec47185ab28ba618c4514501874e23c227fd8af1c5913eec2584eb874e1242116c0550459135e9068d70893319f4d164497893a14b42d044758c264b321d6d3010759112e858908f08ba426a210c44133b1106e82c845d20950f7e14299b105a90eb691b886885230b641328290874f12340204171aa2605c21d1d03f2faa413a191c00327210c5e2a397d0842707ec2e78212858f4394b448d66858716542d6832280f3183c03c42b9984e5c140ce42af88c6118422d8ced1eca4e1c7ae424d8d82124a116c5910102579c2a09a16845709b416b4221844218b436082278006192a110d36f1f163efc22e8f9a8427432c898845d21ed07ee0fd84990b32118485e41fba1ae452422e910283d343bc88f845f1add04e602c933482373e2c22d8f9a81bb229445688d909f623ba05ac6a53025000e05a860700064c041368051871a3e12013c22d1aa1000e30480b51e76000c30386030c0a19242ef80dd2142432c89e9019004e4fb43da869900a24d241a18e5f23b2084a028c003016a180c06e90a10c0a44f43048f3b0c0e432c01393ed0f6a1a6480c864921ee0144a0781fb2606046a06ec64923b207a430480b51e76000c30386050bbe17b406e9349068660949f7857709e204e4100822104263904730980f1c210886801901d1a16406c7758469202a4b8c80f8623069a21ca109c04b1aa2428c98d846922824b8c8944201a01243340258e4882731f04919822b02721f04919822b040242948018d252146390478184690c9a0b1c126909d25c6))))) (q (q (q (ReplayFast.packedGroup 6 0x102336c76b00810fe61fc80408cd33804020412382460102070c0e10081199e33d80408cc71f34020459f8b3e010201ec03d0081197661280408c9353540204385870a010231ec66d0081169e2d380408c73524c02041818302010207fc0ff008102960528040866f0cdc0204637b2960102314c9190081189e48380408c27217c020460996a20102302d947008117f6c3180408bf764e402045f1b24a01022f7d781008117669f880408baf369402045d59ff201022e9ccad0081173e59180408b9b304402045cbb0ca01022e4d8f70081171ea8c80408b8b326402045c3967201022e0d46d008116fec2380408b732d1c02045b5a62e01022d8cc19008116b6a8680408b574c1c02045a1a96201022cdd43500811666a1b80408b2b45dc0204591a8ba01022acd48f0081151e96a80408a835224020451ba92a0102274d4ad008112c69c68040895746dc020449fa2d6010210fc21f0081123e2d58040891b1714020444b8b860102222c5410081109e2a380408817164402043f58e9a01021f2c5ad00810f3e3a98040879b176402043c98bae01021e1c5d500810dae2e9804086b3173c02043418b9a0102199c5cb00810cbe2e480408653171c020430f8b2a0102186cf9508b63e1217ac07f03b50aee32198232ff50ace159903f08d63452159c46d08ce343a119cdf1003e4eb2077c65101dd081e9b7862720861a8482241bd8c8658d4300846d0d420c3a0b8cefd0081058e3578fa6828301042b885630ad60f3c2ba81330e261752099c0410b9e0f0c2198163008204cc37b848d02d6050421783cd241a06f20b1c16315e505060b1814102e2075c579417195e6010439185470d0a074c31e8a7882c701042e783c30e3e0104103854702c604cc1e6848d11e200940b882bb184211ac617417191e202fc0b84207928201042e783c300de10cc0b5c0410dee123447841638082173c1e1991f0e3d0506020842f079205040b58207091a058cc3b82f4840f01042e783c30e3d05ae02085cf0786647c21886f682c701043818133085e0f343928723091a058c15988f1184e6304a6797870a8e15044a0845300de05aa0b1c2330082123409985cf0d9a0ca447841418082173c21783cd07860f24103814106820ccc0eb8275323210cc15986f704661c0c0b1936f0d9908ce39387232d49081e02083c30266173c21783cd08661bdc2468c2711e206f6159817191762cb20b1c0410266173c21783cd0786050419981d7323210cc15986f7091a23c445d8b41169a117459e414180820f0c0e99335091a461c37b41338082173c09981412a26058c4a04133826601020b1c04102824c742b182070ad60f0c0b1821d281a23c40378bc115e610ec7d089c301962d7a0b1c563040e109c01893e502e105060208563084e173c1e1857102c616240de836b028215044a082330a8601042c482f5928205c60b888f0846701040de8541159e0f0c2b184270ae20dac11989d485a31af4411423382da2e6a0dec0410ac6109c2e781630b12654499b89410e461a145ed99bf02e301bc579416b9616301c58a41638082173c099c3c3091a47f437b41258af21bc417a40d5808203943a198f6815f010409994ad02e21654b14824f04a202bc2d580d52ce217a4392812502c61504346815e82c701040998251049e217ca568171015e0354b3881252422129c980986a824b010439285e90b560fdc2ca957d0d1a312206ac041015e04cc128824f2c5252b40b883f710be165406a8427008216ac908816a81ab01040578163296204cc1289629295a05c41fb854101aa1a14b868c4902be55f2057c04122fa010409981630466217c12794ad02e2067c4a082512c5202bc1fb8c49024a0b441cd81bc85a309440404125808252c409280d584a6533ca4d826701aa0104a4894ef0b9e1b3a092c4ab061a1ba4a1e81248467093c38d4163808204cc128824f2c5202bca56817107ee0a1442f81eb12420e6c1ac82330ade15c41e882d1311212a40b142338082217c05794ad02e204cc127839b04a60944b1483f70b2a0f9438d91dd2dce0cbc5a785410886020411395430b9e1cf4119432f808204cc1fb824f10be02bcb14825107ca1c6c2d594ad02e2165419796ab0a3d0cbe0208133049e1c6c057832f295a05c41cd89212c52146c02094ad02e25cc41fa43e5808252b40b8839b12420fdc2ca96ab0082058c2d5852701024aaa1acc041295a05c409982512c520fdc14283bd07923f3c1ac416b87ca1482099c041295a05c44a0813302d602bc1ebc921073623c40378cee865f0104a568171128104ce0209629065e52b40b883f7050a1654c20808105b20b5402c8133084d08ce49083d6826701041de800d2c5204cc0b580af295a05c40af85f10a82133426e892107361c6c374823300065244931423384f208cca4887d507af0ebc225438b88ba3c52197c041065e217ca5683f70b2a081cb5082d907ae04cc0b580af02e2102ca4d826f0715102e0208ad51fb61aec2ec43d780b24b6a1c5c92108150cbe020816b065e52b40b885ab06b200ac1f299890a3d0d6602083f7296d0cbe02094ad02e20fdc42f859517f258fa099c04102d652b40b8885f02660cbc1ac838b2c7e0464a87435980822794a5681710a820d64040438b80820cbc2d589e5295a05c4cd7984111c1) (q (ReplayFast.packedGroup 6 0x4e0408167002600b4015807d1e762504145912d1d7a431c36c84bb0bb50a2e29d913708ce43444038eae84cb1b14129c233044d091e247840b342d08c636283cc8423036cbea82a88403117c6ae41d1a20a19e42348d44829b154403f814d038e124c329414d8cfa052e03b8447029501de03b807d0aa2110421f86210a71049e15186a90d4a4432046c4670d52439a045caab11d2574c4c44077824e012c108945500fe124c2a881d10462091c0e585490e8609bc1cb837b091e01fc212825300ee051c03e80690bde1b24046999d2ab205340458685034e0fec45f80870402360c6e7829f0972362a046c6850a7e02344be88dd2f3e597a123c48f0aa201fc212825300d2175424985ef26925e1c051423180fe1b5c24941d180ee4db403e855100fe07440e282650952004411886d70b7e4c0413c824701d662bc12e8e6d1cd2119c727423180fa0994129855100fe10942549301046202fc45f84b484cb071424785513311094e2a8848f094219ec0e29986848f1b5c14593d323a21604a85423185c257bc0b04211824e052e2a884bc824f012c2478551000609cc093869f0bde1b1c36086cb2696164409191f71f063e747af8f391f363e8c7cf864d0e5617e2093c0030c9618c47c180030c9618c428685cf0c5a154409381c504da09d413981470296005c7448f4d1ee60d2c25b8a848297413c80790931fc63adc882910911261a6c123404b809605ac2a8848f06d61f2406d814b0d0a156c7c74209891e12fc1b5404b81b6012a051c53f014500762f59491003908066d98db508ce36b20fbc0232489028e4e188dd084625f204dc09b08b6119c75c409b9d661184756408d841226f2025c04b087601fc46e404b8cfa01fc03e80dd0dde15440d3804b04e609d41368f3b1f0a10ec051829318760adc58697052df20f4c046809b0f760b540b088371eea07dc72d90151d7a0c5451682c120b507de278830a81471bbc06e807f0cfa012c1398f8508763cec2a884f1034e02fcc8285b709662c32025c67d00ee154402580a326da08c2051c5510cfa012c03b91252192116c9b690f4809719f40a380dd0dde154402583d3320a08440fb88bb0462119c9809455219a432c80490d10d420adc13790890d9e253a025c67d00fe028c79d820100964c0437a823108b643d2025c25308ce07dc899901700963972129d129320a405472d804b817e012c1498b4a8403433486590c904624c0410086990659028e33e82650d9e0b6477a92b1148a10ec724903d01465b4a118c6f508c2119c85b414b829615441cb82312696052a118d3ef03c1052e06d848f0aa2194c28e85ad0f922fa40a583971fa5052e2a8848f0296194c28f81c51922181c31e42238fee203440b918b0f4e0bea104c8d9084625ca0eec4030aad076eb628946838f123c113850d34390636250867a82ff54ec2bc4127844e1434cf940dd8aa216b41e687c9024e036c06e85f702d715440b585ac81bb15441e685ad0f92049c2d680db01ba154440c816b879a05263a184be81bb15440f186930292037406d940104f503760a480db0b5a48ec27597a90aa2078c1bd81db030a0f343e486ef0d8a0e6406e41498aa20f342d687c9054e049e3628603275a192a06ed79901ba23a2069cc551171026e05f808d2301019604d806505e9026e03f806110b6071c04d8653054e13ac20b84f6813701fc030885b00c60e641cb80f1074e05ac9808455286609ec2ef848f02fe145491b8b61013609040038ae50af21f241d784be81372d841d3801f04625314008810d01261bb41d784ec80cb018403f81e1072e0e6403285e70bbe18ec31f8ba504f61804153803704820e9c00f84e90e0a034c2e3809b1562198455540d381a6058424780ad0a410196030845500fe07841cc839706f6049c030800b001a00141aa806500be09ec0898223085e48dc1d3860108a2123c0a4816103d60c3c27485fd0412090434b82dd0e8612142f083d505fa11cc18f85790fd61f943f3849b10561ffc44485af031a0bbc22b418d8982063421d858509890526247840b0292128452f85c725fe007c23a406180fe21a491b8281072e0e64030925f038e052434a884280c301fc3688869246e09ec140839101e20e640b58703072e0e9c17a806103ba201409582611556177c3f7843c83bb21a491b827b00c21c2c3338007006a04345e182bf04a60772385cbcd034a10fc056841683bb01843398869246e03c43338013006a04349de81dd050e1c245948f391e7a118c67547098ce658d435786a5221e118c6b241dd83ba5b9c2e74703874e01fc32d929b046648f4a2080ef0152002400299d704c220140ee81a509bf123c26f44d585b2208a186c30d1f490eae37383cc807f0eac26a86a3007d081e23382068df708cc45346f5a18e43cc22e91248a731a5425081c5082d010629c80408a131424020433d867a0102376c71300810b0e16180408dd34e94020421384260102116c22d00810f161e280408dcf1c240204317862e010225fc4bf008115862b0804088e311c402045898b12010223fc47f00811b5ec2580408d2b60e402046158c2a01022a4c54900811a0ec358040882f105c02044198832010233dd3a1008105ce0b9804083bb0774020414d829a010206bc0d70081109621280408287050c02041318262) (ReplayFast.packedGroup 6 0x503491b8035236a17842058b070412112c26481e70af204ce1dd813283cf07ac1dc83cb03ce563a104c20902160b5408593fb041233e47d984631f31082699685e1160e177c8da9237281a1154bea848f0b22128437681eb07720f2c0f3c2b5302d05fe205817f185e30b468b906908c6079c828417f881610e40bf8b011a2a2bf42308d1103cf1154bea8063091e4c9497e417f881611b42328c2918560e8c827848f264a162a07bc6872c6a1c24350905108c6345a077c24521be079c6b040798ba601e205ac449159d01e62d982c9159d01ce299844080d7230419e404f804e02d40354013894a153a008c74301ca196c00983590666123402780dd00224a6c039823304ca02a49169543041207342bc850b024205fa039c04f002648c4008804f00264f9406e929b06b2550c1918b05044e18cc14985e5275a0f1c399880f302603bc3e0923305fa01e4138822f2f32161c0398211128103be416802701ee2d64697401181ba013c009833306b21d0c0728011078e1a049d68227245a0a240779543246e18348da83d526d6474412e85a281df001c32d98ef0bea02a407742898026037400883c70d020d641444011809e004c918801306b2013c06e8211000a001c1458b5507c2180c8f08b05044e18cc13a93ad1eea004439b892126f258ba145cf95042233d41c684651f0a3e9c91b923d09b22c1411386331e7611147d682930c323d3c2ff95e7068a2e02108c427039a48f407c8f85264e0e32077d53b0a150376027801306660d6432d874301ca1b1405480ef01ba1114285923d2a8608249f281d9800e54ea0bfc131057a150a06ec6c501de004c1ac83e1002603742a7865b01521234199874301ca05fc94d40ef809e48c400940dd8d8a013c009835901ba109c0e681cf247a550c9ad827e809f004c1ac804f0d8a0fd40778211128207641f080dd084e075c0e9828b26b60ddc13c894d045e1cb2145c60b25e61a1497b852483b3013c00983590422250406e828b01de1b14aa181d926b6144a153cc2708a507661ac81d9072e0374362954326b609ec5b586e08517004c108894106b203742d9801304222504027835901de1b1403f954284230844027874300260d6419986c501de0a2c1f0865b0152039410493fe8517004c02783590d8a03bc1458210853f127c166982e851716cc1f042498f821f0c91987dd161a0bdc7ae421181de013c35d83f50d8a004c246833306b21d0c1f0824904224d6c8d882d927165ec4462421181ca196c05483e1088a4ffc0d3865b01ca4c0410891b105b20a7a124c74301ca004c1ac8333091a013c362865b015203bc12483e100be0a2c41793fe8517013c36280ef00260d6403883e0849301f41f042118ca254ec58781a98d1a001c43f40ef80260d648da8b5505461b82029d04d08ba40f2027c0ef0026123419983590e86039410881a900a60a2c1918b05044e18cc9d6804f0e661cdc1538027101e09741138633105a186414982bf04921f0491982fd05621b8217ec5772e963cea153d237253646d45bb969085170a2caa18941084e48f2029c1a916aa03bc10886e70026014c99b8333160a089c13999cd275a0f4c39b8b772b6506a6077801306b23b5c0d48b5507c20c8cc7341a99f2a0e3467a8f8508ca4ff47d38e8b0352050a145d54327fa48f494d857f02ff1324003817e842303bc0098359054609941f04209961e138ca9d40ef80260d6437d801306b203bcbea938b02cf609407c40ef80260d64222923d01de0164227822701f103be0098445247a1544281848d06b248bc22a93ad1be22f1c07c96930e0101f60f684b1043a017c038841526ca4ffa030c4c10a2e3b0a009c06100260f3c1e393ad044e01f40779349054d03be0778013079e124a077c07d00260f3c1e393ad044e1a049a4831e80fb004c1e783c7275a089c03084bc8027018403e8013044e0c2c318830c802701f410886450412059c077806105160a9c02c945500250a2e03e80ef09250846104807d01de124c108420980fa03bc03084930755059e03e80ef00c2124c1d580dd055101f607780610d921b141fa86bb06820eac03e804b055101f61d5805904220204b1c9335005a4d24980894d2f0e01f40b39405181649cccdf40ef80c21d0c07786c5074e0eac10485b281df0184119826501de4d2437340ef84ca08cc030886905fa0d0c077810d10b611549808681302e09eca87833116d5018632d9237247a510494d860d236a2d541968259001200141a083d506960d54132823330ea02a422a836105160184b4b43d5878e10aca23868086ab2d541a0849306972d541a0923d0816151c329867486831b2436282fc865b51045aa813a86434bbc93d42f585ea0a72185c26509250a2e1a08359065248f433b934c81df09940778b5506b20c2a077c65b015208cc1328359065203bc376831f00c221a491b923d288218348da84cf012a09ec12c836105150c7e1a193010ed20432159c2b3208241a42348d16862b4bbc12c430b84664d2425e418383060c2c27984f51e210c2e8618f0a85fb1b44153821124790bee14e82f508da11ac30242f59f6611a47c442dd9f6613cc7cc42d5864211b42328f9685833f047db846d19f90a8e275929a80230fc4b27962100210a7e4ac8a550de6291a145d405073501f65bb83b323c5))) (q (ReplayFast.packedGroup 6 0x146c1588043807e00841d3828b044100fe28d87f3052a196c01081090a360e9c159803f044e09cc31980430d62030a021c51b037205c2010c51b00ca0434077802101ee010c1ac8047015a06e4226404780ca043402383a70032146c077802101ee010c11385e527ea112c20580a900920842056c6a50d6207a2024c0190a3603bc0108065021a03dc0218047074e089c02484a5099a08cc2138941088a0d6432f861f075e016ca1f81a08087122c02180110159011e032810d01ee0084023886881ef0064032822f07d230342f293f503a1011e010820900310086077851b0042177c303860d045e03dc1ac812a804303bc032810d0032146c1d38ba50882001c002802127ea2b94a9d85e5008e0d64113812b853a0acc1434047aff2467c07b402180ca11040028021174a006428d81d1023604ec12c804702560e443854047974a00640328441000a008408d800903a20964077840b0a3606741f2817b060208441e184cf0022011c3458f6905d20b9450040f7858203dc339411b8816112c264821082170e9c8ec40ef874e498c13e8065021a042c169827b246e03bc3078206821709f4032810d074e4b0c10380ef246e1104c27800504a62e0a077c51b10d237640468359027900661d3821324c600641d38233044e084a021c10b01dd006610982bb00860d641098643003210f428d82af015a01a408d86b90d4a3e6a08dc11b0d4a3e3422d8fb68237046c7da40ad8be61a9405642af86b201b67af82af1ec5010e00c843d057a010c036907f2086414c22f8d190212120c71e406d8086146c03681b98d463da2036cf6f0087146c03686b1008501b628d8fc90d563f3201fc03f00da0b1c35581b8858f4464875845b22a901b6358806c857b084c15dc06526964fa4086429d858e0acc83a4213853a084c00c843d00ca0aec83a8dd108ee410215dc2bb053a084c28d827d23c90aee00c843d097a0a741098019087a146c1ac82bb058e0af409ec13d0fa50b1e15991610d56457a15ec359003210f414e851b0fe6088215dc2131ec904860e68507024204c214ec019040e146c47c821300223f1a109c019087a146c1d3808d0cb600441198207059a08bc20d86a90579081e1d3936b003e4c62046c51b011a081c110860106b209f415d86b32b21081e28d86ad0d5e081c13e841a840f0d6413e83a0811b146c04682b30d421abc1ac904508ce58d2046c51b050e0d6410986012c6a02341034287850e459c3549082850f1acc353907e8033146c1d391d9050e006415985df058e0b3414e42f5a6024d2413d42cd8d661a9c83f923d208a11ac22e8d1b2692415214ec2c70a360e9c8ec828700320acc14e8fc10bbe17b4355907b20ea188c30590790db21a2438784f10892114482842c7850e00647e3851b074e476414380190566177c16386a9210648f4117841a858f146c1d391d9050e006415985df22ce48f411782bda1de117488f42b385660af435086af21090af615991630d4a41f2159c6a30d621ab483b4287874e47642ef851b06b200441178287044e0af4b1a429d874e47642f085df0bc6146c032800305660d640089635045e0a7415ec2130bba1a94357812708b6438a159c2bd074e47642f085e30a36019414e8003074e4764159429da47a10fc1438009053a06f215ec5df045d0ace28d82b191f2206a143d2550cfa1c24143429d8a0a12b214ac3a724c50a2e119921885134c041ef427d80ca1552132ce2108ba389a130c1bb08c606dc0d8846d212a3ae49e48f1684a70f9413d8281170e0982122c43d087e178c2f08009095a06f2117c0650a890826032844507d26762100c10923610746247840b094208420dad23704f501261ac832f074e08cc2ef85e7036a132c02441bd88960cbc003800508e60084108410b8d5602b2032c06508960824085848f037a609464841bd80ca112c104810b020d0196104810b074e01941978c910166041e14e82f508d611b47c340b38c62089a032c3a700ca2c1c9be85e501660d6411382090216041c7e38d0308d63e4a083c8f90a3502ce58385e5021608241d380b3044e21a2059c3f9160e17942f0810b011e08241d38ae508a2018caa691e105f502b60e8867908b60802032c065020e0e9c11392630c661352032c1bd016615cc2b882090216041c1d38065128202b41ac99d924624ffc980845108a64dec15085e7001a46c425686f10c3e1fcc52940c18ae615c4060413d8d621abc16340ad8412042c17d83c280cb06f4059820902160e9c11783c3015a21a4980813d048a12b4a19948504b201940f084d317aa176414a4245828e019209ec5e30946129c09e422f8412042c1d38359045e179c36f85b10e7256441d791db007a146c12e88f6845f15442138209021612b4006845333b106f60de83a704a506f61d382330412042c0de845133b106f600883c3016615cc2b88209021616e4cec40c189964d72059c2110152196c108822f07860ee40f581f103da082408583a70166007c2ec9817018200c412c84e7027606f411381c72abe0e245e641bd96c203865978868816707ac0f883a7016603043ab83b907960ad4104810b074e0384461851b01da06f413880a905661a9465340b381520e9c059827c845f08441dc83c1074e0d6421991f5075e2f8a108c6ed0af204cc1e14209a65a) (q (ReplayFast.packedGroup 6 0x60949c5885a807705ac6e08043030a00ec9c24185830a05ac07b82312f320a72118c16b04610a7601085b7098d06169c38043809605ac07b82a9075605dc1398185008637ca0c2c16b01ee0eac0258021008a22fc11882b682d703dca9588f1004a3d8207bc0f700fe0a7207bc04b008a061407b816b017e0a740eb81cd03a60f4c13980030962012c5678427051616848fb871b067e037c2ad84fe853b05ac07b81a7028601440c2c0f70096609207bc18502d6012c07b829c83ef0d340fb418587c205ac213940c82d705ac0c28dc0854f008422084190f1664540be4185830a05ac9c3830c830b05ac0c240cfa922033c00e4243855e647210cd1b1118906160bb93fb0da105ae0258021008a00841534147891e496a051c3a91171012e2a8802111e2012c051816b087a177c21f8005000e503433e81470aa20084247845515ea06148e2976682d71d0c072804b028e1544247840b15de042c34a85cf02974774b96821881471644025843d0bbe10fc0028455028e012c21e91dd0aa2048a025c0a30096154408340a38296012e02582430aa20084365858902d611fc0c281c5091e17bc9a5812317d201a401080a282d7154464885510042012c3658589048648bc9f782bd0789012e121855102d6012c0bb922f27de1bbc2a8848f0ca6612415ec1e1072e5dc2121c551081612842728147091e0af4cfe8242857b154424782c10bde0af2160c18d00421a54c8a8868857b15440c6814f081612842728c53028e123c9a484550cfe002c0c499fb14e64b34bb29324851723c400b802505150aee6cc8d9b08ba3682159c71b0c6a1c5c372836e85631f6c2e141678aa203dc0b342af89461b74336429da71603e214bc81907c10a567ca84951f4d02f6ce680bd093d0a2e8008ece850f09b417f82d88163348c27e8d28803f02c400f427d805e667a129c0350072127a122c44900de33ca117c28d15c63b843958ee48443017407342139a4a4244232909e807f3afc01f8eb4841344d47cf846519fd081e181935b29ea3bfa100c40b03d64cccce68579006a495a0f4c44515e233cc038979b006a132420593950af1076622584c909b2102c374873d25360ee4003953b042106e689c90ff08ca355a0d6c3e5079105ee00c8f60818700640614163803213ac22140658032013e18783c88003000400c804f2562044ca1080652a8502c600c86ad0d624172032c019009e4ac434f84eb0161013e000869f0032498c113863109f2013a00fc01920be1acc898400180323ea400c8831003200041828fa68003006400f86850002058c00c92b100a74dbc03240018d3e006413a850d24c609cc13682f900fe153c79d84f100a61a948198ffd0002418a029d0a3227e000480d401f8d3e00642d5801f035a15444a0805304ea09b42869263044e557c2ec9615076a0ecc0ae83711ec22484352817b1d4d014e03a8019256206e4357936d00a506e600c8fa6835b01fc2a7417b86d2145c17787e881e703cc7d44171856e0a5c45c412789d64e12079c0f319f6049c7cd84651f7d04f62a88427281a0912093c0f30ce233ec07981271f36118c7da4127824e069c0a14127a68a181c00c8bd308820024002814324aa187c29e811b088a068413592ef06ba1654155969082130cbc225857902363ffc2f1843c81e704240798cfb08d63efa079cfa901e618c4365822681e7049c0789825091e18c41a1922f17a603cc2c8813d078618e428183c9029304f4002800b042211cc32b9257184e67345f99950827b0c3c6134127824e04ae00c88f0824f60942c8848f09e24fbc91793010c620f341e492e30b620c3c7e596b519f6406478f8ec1069e14c2084c109024e2f4c7c5810b82165f52093cca518ba181c623410d8d362c82084cbd3021234d458b810d1ad61844a268441000e0014bea8ae509bd043658b8bd3024e3f2c28c863b290a043422a80050ccd049e36c8b1717a648dc68293d9095e176c66c97d5091e0432084cf8b024e5f54084850f27fa187a093cf8b08da0424bea848f19362f4c5dd810d89c2497a084d7d508da042464d8bd30217123c9ec840b094215e437f8441000e00145724109928203de21385512c3d008e747861f034e03dc2228edd03563dec7b38fa9003209d45678fbf02de09a41378f531e7e4bb401187c12466502c9298da305265d1a07bcedd035a3ed2035c059005e01aa077c1d92535030e246807880cb0064029905c807f119466a4021804201949c5803f0032328c00c8fa4815b5b6c6ee96db189a0dd2046c3d9176100fe0109387007d0196010803f0cfa006406d4049a25e355c23190fe804300fc00c84eb022a012401093850da10126205940c807f00fc00c83ab079a0524010404780320f32021cde708b6377a01fc0190a020c32010c01906d6123c2d940198032102c03283a70042042401f934b045e0fa40c9936f0bbe08cc22284a133a21104046825d1c06438c23b915e807f008428d83a7007e4e1c0178b550882010c8ec812a8087008401f93870a362d541ac80432c6a5c8c093846123c9010e01f8021005e042c220403f807e1b9c01f80470646010a023c3a70c66089a021c021007e0044084806505b2010c13982b72bd1010e1008020807f00fc02180470a3604ac0108275086a042431289931565011e1d38233044e) (ReplayFast.packedGroup 6 0x14004802901760094067836525e1033e00c81470ade32142538869049a1b1c06782d90aa64772054c029004a0c5202ac535069223c2004c00903d600a405d80250032094c31b94bd088202bc2f0805501521344071848f03a203f492b859a81c7002431b8019004a00a405d94bd015e015405484d104a611042f08acf01c6166c07a80fd87760ecc00c830f030e07ac2b0857927ea0b6a07ac0290012006456780e3004a250429a805504a64e1494d844101e6177c05d94bd015e18dc91b856902fe15340bc88b881c700944a08535003202eca5e80af00aa094c58e8de511e102a61298667093e107412c40558c6e0064099844b00734ff42648200801300a402a865b253648f40548007001254ec08d400980325d8c01c8005001202ec012894104b2068c977819b18020d94c39848f0cd2048c1e185630215015600c9237005201549fd9385056e3154bb197671171015605d80190052009491b89411c1a0a0413d82f5049e0944bd080e306b2317c9fe839b0d9a5e9c02a40e385aa3ecc1308cf880ab02ec00c8025073619bc45f85c2805302ec012894100320bfc02a802906b2038c35e80f518be19f4017823127fa110437493e5159e1e2c0118a31045d03d607186bd00aa00a41978025003202ec07a80fd184e5d1c0c38bf3015d03f602a80e30176009400c82ff01ea09441c3819304ae166c1588219019623c207ac0e30d7a0154014832f0176009400c82ff0326020499a9919005a1d3c10182b118aa086406588b881c70154014832f06b202ec012801905fe064c16c86cd00ae2d5499a991904060a44056c8bf0575015601280190176093414340298176009400c82ff0326250434f8029005e08c42208081159e18443c5825100aa14d40ab801706b619ac1a3813f06261872014c0bb004a006417f8193128208fc2ee80ad159e14d4014808104a201547ed80e306a65b6cba3826f045203d405140e38e3604fc0c1828d071500a60128941003202b4567853501760bfc0c985dd047e00a401692ef045203d405186bd1fb654fc134871b1012165a056c0bb004a006417f81930bba08fc12d80ad01026464004822901c603d41278ea311723f6c14d81fa815b006401281df091e064c12d825100aa3f6c16c838708e22bd4291868f0d8602b464a864f2bf21a1424c40bb93aa00944a0812b00de083420480bb0eea308a05dc0bb07ee04acd0a820d081200944a0806f2b4a1ebc3c480fd0132166a05dc0bb003262ba05dc0bb003203ac0128b5f16b6042c70f81851ae2309c906922f034a11ac713418596b62d7c0858e1f260211dc1688e28817706140f2801901d6009471080bb0892238a05dce210462330c05d846324aa111471242318cfa077e2228246830b08c404c81e5030a00bc220828303bd08c60f2801901d608c40128941003209946b88c27281a310c99685e1160e046c0e8823711c614d46644265804a006426b4231803203ac012894100de35c49068cc283cb079400c80eb004a35c47108e1f241a117c66141e5803203ac0f2421984ca387a0f2ce1f08ee09943638e2883bf006445f41a595d22bac085845508a648bc66385e519962c1c23385b919910616012894100de006407598af198505de2a7802082e3006403c40e3891e038a09ec0190e860f32036c0251281012e05f806c80870e0c4b1404181ae116403183788077100c4ea4025809600ec00c80450086109c1ac832f004a238c45288dd03ca16342d2849d087604f42d097ef008202fc59d93f6827b237421d849d0b4a22942c681e511de1c8448b849727ee2034cdf88bf08f253743958f92804b010c0128171007604cc197844b084e012c09e8aef0f9e3d747b2845d1ebd05c601d80430096006402281710b42010405f8d95004a23c20b8c03b0032012c0218acf0c86109c294804502e2229446e88ef03ca1694224849d0876306c405846e82e3012c0218acf304a00942248f5e80db22fc6ca404380962b3c0bb803b008601b400c86c7246e4fec0259825089205c20bbc03b008601b49c28007003249542eb800501ce48dc36393fb056e4e1c0259825008a22fc2248b9f1aed03de224904e81470adc051406d809600ec02198250d821b1c00c804500da03dc0bb8185010e2acc64882ed04e609b48c88b3507fa5f2c4cd960f12a10616021803b01ee05dc02598250d96006446c8c91089209d47b998691f4505de00c816b817223c2036c04b0076010cc12801902d623c4043806c82d703acc57842881ef012c021982500d9010e0258043014b5f549c581068087012c56784bd014a275401d804b0032010c052802f08821e2c33e840b054e159c2528561002e05f416e805503960694a8b80eb06be38842308e24814b03dc2a0804b0e36177407b8541008600bc91b8441014a177c65081cb2cf903de01d801901ed05a633e84bc808700ec00c8043083e03de04388f08087012c567803b0032012c02286d701ee21a421c8043128e26f42c6809f08f6581a021c6d70892169407b88690076006402580cb164a010c243816510420d1c3d980eb2b0613ba07bc12b0075010e91b878b0e362e940b483912bbe077a01dc03b02d603dc1e68043125605dc36886c52f3248dc14e404380964e2c025935b02d6008407b807108a611449bd8cdb2f36086201dc03b0096)))) (q (q (ReplayFast.packedGroup 6 0x195c366808318161054115408386b2001cce280932a761b3400c80090256017c1f28083013656c41ce80908137024ca9d84150556099c15b8091917632d2041c359004a006461380bf01d2168406f80832bba019e4908cee800f04ac2b7805f00120f9400c821b0b2a173410f83bd077e104c00386c700ce5d9c05f808f2fb1019e1ac832f0d8e47d40b2852900120f9401289410032483413a93e5322a09ccb17822d037a0ce439a940703fe24844a598bd0a55001e00483e5043648c41ac801900ce1b34077953b33b2001c9f2406780120f9410d92310b9a15bc19781ed004a0064abb937d24b21a740de800b0bbe0204210405f80120f9400c83cf086a16d42078433076e0eec02f809100ce024cce295b12a76542c13586cc8123103c1e7843307760edc2188627017e19742da843507ca07b4012894107860fe42af840b0cc6215c054969102ea024420c82752c4666fc04d85928123335c659853b012102a64a09841087e335c65982e301231dec284405f8012103c1e7843307760edc1f29643003216d42df8435004a017c12693ef04d6542c0748c0b2d22024c9c28c9100cf002420785bf07ca07b4012832f0a161ec44d8405f8012103c1e7843307760edc21880190c4e16d42df843503da009402f832f2462019ccec8c0b0f6209a42fa82ab0a15019e004840f079e10cc1dd85b50b7e07b408480ef338a1b3202fc0bf07ca07b41e183f90abe198c02f88bb0051017e605841902ea12f2014ccc1197e2b9c23084671976042c65c400981760024206820d0be20f3c012894100325284a3880bf0fb60ac445783b700de0b6c17f8cb48013017c033800900523242033c05f001200a405d810726020c6a02fc091003204cc225805f015e019c37891eb0151019e0578019004a019c197844b02660244014854f27825a3c0ad976301e902be00c802500ce017c0488009005202ec41780a9278202bccec8ae5000e606a057c01901a502a600c802500be0d640488009005202ec2c884dd019e2b3c96299d9049a1b1ca9f80a901e5019e02f832f089604cc0488029017600944a0801903d6061c033815524161bc40498bf107ad019e02f832f012202ec00c80e30062019c92b808f2a0e02ba033c0bb0052002402f80250a9e019c0f5832f0896046c10840e380be00942a780bb00320cbc0c381eb089604cc04880090b3647a41d983f32e7a1a1407380e3042204942538037026e1af416d413785b61b0430b949081c7006402f8091004a166c1f9973d01ce0ecc32a80ba80cf07ac197844b0266009422a85b90bca2b9458381a880bf0d6404880bb004a003400280672602017c7ed80cf0a9e65440ad850301c5033e2c882a080cf024401480bb0032033c0338c2701eb5d9c478406780160cbc00c80670ade11cca9d85e90bc2038c05795c307660f72071c1eb000a0034197844b004a00640aa814910fd019e0f58005001a002c197844b0266009400c82110de204942a7887f0a16129cae08067047a097ca488214819f002401480f5000a0034197844b0266024405d8025019e038c0f582110de204942a7887f0a0a129c58e823d10220852071c44b0266024401280192d6a1bc457788f0819f002c00c822108960d640488029017654ec07980cf08220aaa067c4730bca17a4a9d856f238a009438c8527159e153c26e80a98dd208ba048c009005202ec012894100320244225832f019e04dc05487ad0afe0844071800b184e4964239953b0bd2179432b813b33b20944138808329ca019c62a8719036622e41228ace82774c0402f82d881c702442258137065e00a40128941015215fc10880bb003220bc071825b08a9038e00c8091089604dc1978029004a2504054857f042220bc3d680e3001202eccec80d3849a1b1c16c826701a502a609b8019019e0244197844b0152002401480bb2462676412686c713c65e84108882f05b2099c9ca80d3aece160c0694137817615bc04881330ae600940148009026e153c2dc811b8a0a129ccec86c71022046a09bc56f065e04cc25180fd33b21b1c323811b80060072009c4a9002503f62b9856f27fe0a8207ac6c133b1038e00c80cf0152002401480bb254602fc53799d9049a1b1c04140cf81220cbc2258133015200a405d8025128200640f599cd017a080c0c381810016003c0478b1d0af2033c3d68bf10735033e283819c812302ec0148009019e038c012801913c603d407392832cee024420882d706c204ea07ac0cf017600a400480e313c60b64537864110d1038e36086912f9e21a2067c02904b102a601480a904b2009405480192ec600140048029017625040d18c0114de0b64360886881530064bb18005000e02ec012844b065e033c05492f10a0e104432a857d042102a605480192ec600a405d802512821eb451880192ec600140048029017600941cd8181046a5ecc53780bf33b21b1c8c140cf81520064bb18009005202ec01289410a9e4bbc3d6825b14620e6c98e82350df25ecc05f94cf230502a600c9763000e00a405d8025128202a4225832f019e4bbc3c5871b0afe10441ee86550dc60842067c32f089600944a085050a221eb42bf821108e649642f485e50cae1c64208836305bd02a600c9763001200a405d8025128202a4067813725e20db49028869049a0b62067c0192ec6) (q (ReplayFast.packedGroup 6 0x1544019835903ae074c213927f25f63b5c9c58acf2802069c79d805b0f16005a02dc4fd1d123dcc0fb8f9e806700cc03f805e8067101c5678025079a109c33e938b0121009e1458ace80030e6421a80270002016c2138033004a0f1c1ac809b2c3e028c0e682952f9a07e4ad6960b2d225e6ccdf8fac814700cc02d842706b2026cb0f8acf014649fc3c58d58814700cc02d842707320d6404d961f0a5a0a5204dc05b06b200cc01280852716016c0128359010a07340198acf01230f842868d58810b014405980f8807b059c14a40278732016c00c8001084e00cc012843500fe02140898127187a0df412e80268003016c00085c103aa63b2000c05b084e0094048803d29e200440008ade8123016c04894a111e202e404bc3591ec1024605f805f032d022e9c58dc0810762bc1a3405f804a124a02dc05b00be01fc478406784ba3da202fc05f0066016c03f8399086a2b3c1e38743008a0094b8280bf07a60fac8e885b527761c6c05c9963194247fc5b78a93151e5b144b4405f873210d400893c700be00cc02d807f008a22fa02fc3c7004a1a0405c8dd30b7a2b7a02dc05b173a016c019802126b605ac20f405b8c86517c3a183c7004223c40198045004a02e456f898f15c60f9c35b4033806600942a881c70ca600de010849280670e1401b8033004a0532019c077088e1544247840b0066128449c8695038a27ba01bc39900b6019c2a881e103c60464010805f091e00dc2cc82e1028a495ca1485152b9e21a201bc11902c200dc14040678aa207840c5818900be123c012840b09420a940f88579011e024c033827e80fb09747154067891e2fbc206809680b70e542a896a900b5017e2b180290b59016e010805f00b6009407685b5315e38aa02fc02504b901765478aab07fe022a02dd66d01d500d600b8c8d1f7900ce01284270042124c012840b084e00842ac80112d5e053c2a38653072a5eec33d802f234500c63e48648805b00840038492803b00bc04080570449004e003800d8032124a004d23133b1001e00c8007004a250403788f0800f00241f280250032001c1878537001a00b42e585610d96004c018801d00260f942099563043a50cc1b081b510d100c629b830f01fe06040c394e5073500b60168019004a0024003800d0a6e0c3c01880ff339a080c0c08187256a00cc12a824d29ca017a018c019004a0024003800d0a6e00c40a881530a9e558c02f4031805a00640128009000e00340148537061e0f940f6803100fa470c10e82c32e420efc2098fbb1892017401a839b02be24842228ce3159e1c6c058403580120064012800d17e61b1cade4031861e016c5b6829f110d00b600c80250012001c0068537061e0f942e684b116ce165407f8413006200b401a854f02aa017e1cd8066806b00a418781ed003202dc1c7402d8012165420980190b9a03fc012800d0a6e172c3658013003b0e6ca5e833101c1004e14083ad04fd00362cf802b322a61042584007800e004c00e80a5004a250400c801d159e14d4009800700120f94016840b07861b2401a800d005e12f2006c3e53082020410d800d026100d600483e5004a0064434841f246e017c0639705184e00d42fd81a10435017e0bc80a2805b250429a816919ed00760148013000e00240f6802500320074980810b005a024402f83b3076e087c16b8082812300a400483e503da009400c84b123864974bc68c0b2d2205cc29097e504b1017e00e802d001207b4014810b0026001c1f285ef004a006428a819508aa179402f93f5042e1bb4366894d0512020e605810680bf0074004819508aa14540f680290216558c009800707ca17bc02f80250032020c20581df031a171c629917f28de0a02041c0090b2a0ef422a81ed0052042c9808013000e0f942f7805f004a0064bc381072e6268a460b839a805b00241f294212ffa4db2014c3bb028100760048013000e07b40128019097a08c400e80092ac60f940f6840b03a2173ca4f8575029500761a8940d117e00a2009c00700120f942f7805f004a250400c824d0d8e1b2c1e1855f081649540099563003a1a0c0918195031e18bc5f487190dca00b410b80912b9632441e9827304ea4cd43a7822b2f2e020a048cc0b192100b61f283c3081649544a0821f19224834040802d04ea4cd43a78c170107315449087e91d09007600493ef27d212c2009c0251282006402f8acf0a6a6094003800907ca1b1c07b801300aa302c1e982732386028cc20805b0e9e22ec6cf40138b9a07f4478400780120f940f6801902660cbc00382110026086c090923102120074cec4013865e00240f680070266009400c809101061af40098c0b2d224a6c04d93ff33b1026e0418019000e024435e80132d224a6c0128c0b00e26762009c009004a0cbc1f281ed0422004c09980192b8a470c07e81090a160684127970f017e02b2041c32f00120f940f6800704220244012808300260d6409986cd0136470ca7795cb05a6142c060823881370d6400380910d9a5084012832f00120f940f682110032302cb48809b0992676204dc43f33b10246197800907ca07b410881330032007612686c7004a020c1f2864700060074b1e8659051e67b2041c4a7010500761f281ed004a470c00e850b0107128c2a7400786b200240128019000e024c9fa99c52a76) (ReplayFast.packedGroup 6 0x1b440318b99258a003c05e82b92f362364452808d115900ae01683e5091e4bbc01594b9091e0f9497785670cda4b1403186d1000e0ebc41f92d30e0d00ae01683e5091e067c1b28acf0ace00ac33692c500c600d2016c48f07ca15742b384e7015a21a2015c48f07ca4bbca5c40098012153a013c3ff2e39008e04f898e80430054025401f8652003200ec01501d5006e3a78080803303b4033401791e2005600a801b0e860394010833300ea01ec00e8017003216cc281958f0af2007c08e8093004d007e00c8021002a006c00e88a70bca16cc3a180e50666005c3464015802a006407c801d00324fa4089401d803e00ac011801d044e08cc3199263002a0064078827302f63d3cd128fab1f2a3ceca07820505320922015c023003a089c11980191f51009e04781108047005400c83e1004e1b1400a80192fce007c01386bf0032008a013c01b003d008e08298e6803f005400c8050803b00641f08015803e005400e801909d60a8c22091d92561007e56f80158042007400b8019003e005433e8b550e860ccc26486cf01ca01d43ef809b0af1007e91b801d002e008400c801f0e860ccc06e80e509d613dc08a81130d9e1324ce281e70af1007e91b801d0032034419a80730da6102c087987505a6029c5c140178042005c24780c302ed007600c81268037005400e82750032005c0188f74802b006c00a817100320a5c36a401b80ea005400c936d0da500560b8801b002a005c4a08047003a00c403480190a9e123c03280ab0a520ab455e98b507b2025200dc015002e25040238019086a01e4a3d854f091e0194314815d2c46018200ac01d002a007c00c801b004e05c440c80528037007400c8084802b005c018801904ea498c81986ab2145000e001801500be2502001c0031f62006c00a8ee5004609bc13481a710364dbc02c99191f8e3d647b78f451fa2186c6d34023834e000c00e801b002a008c01597311035008e0118ee4800700547728003005a09d4011402d802a01dc4a04003802a00f44a08015003a00f413a800304e600ac7d89731308209b4003801b086a3e047c98fa31eb238c47b78f451ae6083c6ff82f10e7d008e7c081ab1d2d007600c8fb08037005400d8019003a174c33e401d802e029200dc0150066007400a801b005e5d0c040984100ae008c13a8049005a4ff487f801b002a5d0c30a80b48093005401794b8805b00b47f58ebb20263964891911300924162016c02d1cc63b1481091451e76419c024c10d267100b68b28e6f204e3fc4764907d164218ac9f14023802a00bc0408057003a006c01185d3060a09e2011c023002a00bc04080572e86007400d8ee51e7600b497d854f159e12bc024816f0112112475d40898356426c85a80a3200d012676288d7228900b600d83cc80470054ba1801b04624ff46968ace803b00541378023002a09cc00e40238066005200dc01b000e156200dc01516aa001c0178ee500124bec225974327fa1ba413e823112824e1491b843f159e0034011816d28ea022200ac013005a006c32181b90092355c772846b21a64b8c8a380151142451200ac0af0012153c2789301002a4082057c5d308a1012600d802d0012177c6ab846b21a61fd475589408037355c016913900364d147848142803700b40048941005a045c9719147304a174c9809021245e434c00d80091dca06bc7848f6d215265443e08271062248cc36d8f3a805b00b40248191015e44bc89c846d1aad02c60008940815f49542e984fa80631d0c00c8079006205da053c019035900c63a1801900620dec3a18435015e123c0328941027a14a4058897315362ac4183812f1b621e8441484c30dd6670c395830303ea4c2405340b18e8625040578019037e04a432440af804202a43a1837b086a248c55940ad80c64b12055c7c9079100de0058036801b002c0108558801702b4005800d0012153c3a181d9075d0036004854f00161d0c0b88acf01522754478816d00de3b5c18e8cf4801702ac006800b015a13ac004854f00f2250426d929b1f5202bc4c480b1016e29c405cc12d1d1502de26d84d9071256343ab40b1833e11f476b40af90623e9a055c00d001602b427580090a9e030c20586f709b613240f593330af2110405597648017002400680ad0dee0a540178081001600242a7840b099211047d88bc70bc21234a2840ad80260f82054c009128102960b881768137026c9be8110814704343bf409b800e03749c399c50d9d02561f38aac81235214971848f0ba102163598fa680bf072c03b403d838a01da013d05d20c21a9c8334017804200260128427002e002400c8115281a0212004c027002e017c048805f004e00f43e48017084e5fbc004405f80be00940018027039e005c213809b2802025204dc025013500f600080250eae00f204dc017010902461ac803fa4620a5201ec025001a024400b84270002009401e9255075e045a01ec091004e073c0e48017084e550c01f8317007902469188026807b084c34283190411009e0128427002e00f400180910a1a02cc2a88026812300640b18084807b00f400c805e807b00f400bc1cd002d01fe0008ab280ef01fc2238077271501fe03f80250926005c1bf8091004a14340454091802e0dfc02dc17d159d005e0128551271600cc1ac801707c214342a887d0802f))) (q (ReplayFast.packedGroup 6 0x361da81588017001456f400980522f22003c001066d00160028ab30006009400383cf079225042e485650b4e12ac1c9830f0cc61ec4006898f01722972002c003002a006c00b8007004a002420583c900da01bc0058005003e0044bf3920d19e9007e00183030712001c2e28445159e30141d98207005500160018009002e001c036806f0016171422280b5003e010c00280030b8a008c7ca40058006002400b800700da01bc20580050791002e00180070b8a111456780d50816002c01682c9002a00940388139002e001cbd8402d802a001c01299cd093e5ac4ba38051112203e2005c003002a00e2004c0251282002c00486850ab6001c7d6400980162b8c00f80070012000c3a1804f131d002600d80092ac6275400d83030712002400f8017000e263c1f981812d1a166c06a806f013200b452b82e72b3a032407d402d86060e24012824f074a06649634009803e263c0018007061e00241b5402b800e0b22011c0150006035403581e8803f005400b81f3000e007c011802b017e3672015c003002a0f6400b800b000e1d0c1e483b10f3e1ffc2058025128207cc00d80df14ae100417383251b2a29e49e086fc803f000c00f80170036002c003802512822b8c037858f067629e45d98383158a070c29485c4803f005c005802512822894571806f05da163c8b98bb522f6031401d85cd14ad006e54a800d80060094003800d079e0f244a084ab0016102cb1185c90aca0c3c1c985a70cc615ec2ad801b12fa66544b1401b9d260b3c3d4400d802a23c40068ab2801f184c202400d804a2504003800d01b6003c1c0800300de001c18783c90c6e00160088004801f001c00680db00de008c562843b073e3e12006c0030016001c0128acf15c625041ed838102de00344c7852f1bb6163c5628a25081617141e4852903821d0c2a58799325e29e2006c00300162b3c012894107022b8c003830f07921d0cc3d88010f360702002c015000e0094bf38cf51eea5d1c002827500b20f82005c003000e1f241fa83c8800b005400d4003800a2b7c005844b001a000c000848f07ca1ec40cf828d1dad002e005800500061e741e6400b800a001c56f4005802a23c400180b100160034b7587af0f12000c0058005001a02c4b7587af0ee216740658223013e0dcc244400d891e2b3a002c0030016032c24780b1159e5bac3d78789131e16642488bd880070f944ea801511e20054006848f000601142ce80cb001e00144bb801f140a0bc404e83e32dd9007e00a848f000601140028977001e00343a1855d0446196c33098a51569001600780cb0ebe0012007c015091e000c0228025155e07744c5400d8006009456f800d08062aca006c00300fe0054478971d000b00542478003008a263a001cab3002a123c4a0800b001e003400183e511e2032c002838314f20c0c00f80eb138e324a00fc015001e2504001800b001a123c567980b11e2032c002838314f21ebc3c4801f144a0bb4ac9401f802a23c4003962514ae0b9c71d4005802a23c41f2800501d6295c1738e36801f002c4a0848f159e05b400183e5003d00360058941091e2b3c0b6800307ca003c006801f833e2accc5b8a94801f00541f298af01da03ac03e400d802a23c4006800b1282123c567816d0ada15ac559840330160e0c3d78adf14f21e2406582f318721fec08181010e1a06ec04c88bb086e567c562400d801625042478acf02da00348dd9711002e003c5578a0505e20284080400f8806602c8c587fd191e2892006c0150822000c24783e5049e547461c937906e24bbc4e382df06123a8c8ec8543048209da005c3e513a9001600a8411091e0f940038005049e002c15989c706421efa005c015049e104424783e52a3a0dc44e38366800b005424783e52a7e53944e381ee8007000c247854f000a60949c5961f020d00160028007091e000c2a783e5159e00dc13a850d192205f497797cc800b123c001854f000a0c3492a8dc0800b123cb0f82a88007000c24783e504ea4e2c00f8003000a123c13a808a800b000c24783e5091a112c9c5827500160f845aa86d48007123c567855d00061234225800501220b22002c005001e000c225848f159e3564225848f01ae01c435a801507ca62bc7114005801e000c225848f159e0f940548b631dad000e007848f07ca00ac016802f000e0ca4001800d075e035c2288453107e00141cd810725362f5439d402f8056003c00a86d101ae123c56783e500e2250429a8e25315e1ad41468f1a805b003c01689411f4a3b5c0d88cf4805b123ca42848f000e0ca401583e5001900ae007848f0aba159c0158007005a00bc9c7862f14c61392016c007016500ae007848f159e00ac61e817d091e00ac61e8c91058a090a015c015001e123c567855d0ace00ac38d938f06c61394016934123760b6409a832a805b123c0159485079a1afcc73402b801e123c01680310066191c228802a80674d0401740318aba159c272917f09cd00be247805a805b250400a848f159e003c0168a31026a3222016c015091e0f943238a3108a2020a007c48f07ca4bbc0cf835d06ae0d94007802d005e4e14648402f88964e14028402d891e18c4020402b802a123c56780551281007e003801e801f003c225803e801f00541f2848f138e4bbc0b2837b0b3a157401587430652) (q (ReplayFast.packedGroup 4 0x1c4ea80091566005400b80cb0002001c1e383ef01b238c2004c009000e003c00389d5002e002406585a9127e463a004c00713aa005c004800b05e6000424091e880132acc00b824b0001001e00380010016009400d8009003218242e6800d004100660028018801b000c39181ed0c12470c20a82850476047cae5804d19da003404b8f62801b069c0dd81b71eb63a0c193800c8037005c1798ab28013000400380090c12005c2e680c51282021c5599039131d00260028015000e04d400c40078cba000600b8015000a00244a08001000e006c2a0808700ba008c00f8ab08047001400a801700122504000800700361504043805d2d8a263a00fc017131a009c549401b802e006c4c68ab103ba274a00dc017000a006ccf289730b762aaa00dc017001e2f740ed400f802e00144c481dd1399002600b800515c6006c00f80090a6e184c00787570d0221e4d198fcc8013001400d801f0012008c3ab802580263ec2011c005002a0c3c0c381eb0b8216641f6840d085a5acc91583d123b65da200fcae30016005c1658a568037001400d8ae315be005c16596c512b1006e5718005002e00544c7809f0b763a1cb2392eb0cb61e7c50e87ff050a006c55583eb23a247bc15a82632501006e0028a2901be2a3a008c005002a1a0405f88bf1b45) (ReplayFast.packedGroup 3 0x3000a002c003800900020a4c3328010800300040039410801314dc4ea4007801228940038ae300021d0c007800d0032263a007c01b23fa0ff400b40098416002415f801d002a001c70d400980021d0ca508a56800f00043a18009000e28941f596e51529001e0038009001e2894000874307d64ea44d297190001003e00086ab001e00342d4921c800b000c002800080071f2400087430026000a00bcc23002d006e24880168033465400b4005800a0eba00ac0cd002d003eb4c8016801b032c00b400985e2005a003c2eb002d000e00183c88003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40512 : (runProg 6 (evenMask 217) (s40512,get4 s40512 0) p40512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [12] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h60 h63 h80 h84 h88 h100 h102 h103 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4725 u60 60) u63 63) u124 124) u127 127)
  have u81 := (R (R (R (R Z4726 u60 60) u63 63) u124 124) u127 127)
  have u33 := (R (R (R (R Z4727 u60 60) u63 63) u124 124) u127 127)
  have u97 := (R (R (R (R Z4728 u60 60) u63 63) u124 124) u127 127)
  have u36 := (R (R (R (R (R Z5787 u60 60) u63 63) u100 100) u124 124) u127 127)
  have u38 := (R (R (R (R (R Z5815 u60 60) u63 63) u102 102) u124 124) u127 127)
  have u39 := (R (R (R (R (R Z5836 u60 60) u63 63) u103 103) u124 124) u127 127)
  have u37 := (R u45 (R u39 (R u38 Z1873 38) 39) 45)
  have u40 := (R u39 (R u38 (R u36 Z2031 36) 38) 39)
  have good : Claims4 f s40512 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,(R Z7577 u88 88),(R u1 Z3 1)⟩,⟨(R Z718 u80 80),(R (R Z5461 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1555 29),Z6386,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2532 49),Z7021,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3868,(R Z7679 u88 88),(R Z189 u100 100)⟩,⟨(R (R u84 Z1041 84) u88 88),Z5661,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u38 (R Z1949 u37 37) 38),Z6596,(R u38 (R Z1949 u37 37) 38),(R u38 (R Z1949 u37 37) 38)⟩,⟨(R Z2784 u102 102),(R (R Z7189 u16 16) u80 80),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z4934 u60 60) u124 124),Z7776,(R (R Z377 u16 16) u40 40)⟩,⟨(R Z1278 u17 17),(R Z5984 u88 88),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2212,(R (R Z6791 u16 16) u80 80),Z2212,Z2212⟩,⟨Z2992,Z7344,Z2992,Z2992⟩⟩,⟨⟨Z543,(R (R Z5177 u63 63) u127 127),Z543,Z543⟩,⟨Z1419,Z6184,Z1419,Z1419⟩,⟨(R u45 Z2332 45),Z6904,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3375,(R (R Z7443 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3688,(R Z7611 u40 40),(R u1 Z42 1)⟩,⟨Z776,(R (R Z5505 u63 63) u127 127),Z776,Z776⟩,⟨(R Z1629 u16 16),(R Z6456 u88 88),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2579 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u38 Z263 38),Z4755,(R Z7707 u40 40),(R u38 Z263 38)⟩,⟨Z1117,Z5739,Z1117,Z1117⟩,⟨(R u109 Z2110 109),Z6648,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2841,(R Z7237 u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4999 u60 60) u124 124),Z7794,(R u65 Z447 65)⟩,⟨Z1329,Z6030,Z1329,Z1329⟩,⟨Z2238,(R Z6828 u88 88),Z2238,Z2238⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7374 u40 40),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z562,Z5224,Z562,Z562⟩,⟨(R u29 Z1470 29),(R Z6248 u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6940 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3454,(R (R Z7459 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R Z7646 u88 88),(R u1 Z89 1)⟩,⟨(R Z934 u81 81),(R (R Z5539 u60 60) u124 124),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z6500,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨Z2626,(R Z7120 u40 40),Z2626,Z2626⟩⟩,⟨⟨(R Z298 u102 102),Z4819,Z7738,(R Z298 u102 102)⟩,⟨Z1154,(R (R Z5849 u63 63) u127 127),Z1154,Z1154⟩,⟨Z2159,Z6725,Z2159,Z2159⟩,⟨Z2872,(R Z7267 u40 40),Z2872,Z2872⟩⟩,⟨⟨Z492,(R (R (R (R Z5055 u60 60) u63 63) u124 124) u127 127),(R Z7813 u40 40),Z492⟩,⟨Z1358,Z6068,Z1358,Z1358⟩,⟨Z2269,Z6850,Z2269,Z2269⟩,⟨Z3209,(R (R Z7408 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z5267 u63 63) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z6312 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2461 u16 16) u40 40),Z6966,(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩,⟨Z3500,(R (R Z7475 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3821,(R (R Z7663 u40 40) u88 88),(R u65 Z128 65)⟩,⟨(R Z988 u81 81),(R (R Z5605 u60 60) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u36 Z1826 36),Z6556,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u38 Z2748 38),(R Z7148 u40 40),(R u38 Z2748 38),(R u38 Z2748 38)⟩⟩,⟨⟨Z340,(R (R Z4888 u63 63) u127 127),Z7754,Z340⟩,⟨Z1203,(R (R Z5871 u63 63) u127 127),Z1203,Z1203⟩,⟨Z2180,(R Z6767 u88 88),Z2180,Z2180⟩,⟨(R u113 Z2928 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z510,Z5121,Z7836,Z510⟩,⟨Z1394,Z6118,Z1394,Z1394⟩,⟨(R u109 Z2315 109),Z6868,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3318,(R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z5428 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1507 29),(R (R Z6345 u16 16) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2507 113),Z6994,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3555,Z7527,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R Z7589 u40 40),(R u65 Z21 65)⟩,⟨Z722,(R (R Z5491 u60 60) u124 124),Z722,Z722⟩,⟨(R u29 Z1567 29),Z6410,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2552 113),(R Z7041 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z218 u37 37),Z3876,(R Z7689 u40 40),(R Z218 u37 37)⟩,⟨(R u93 Z1077 93),Z5693,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u39 (R Z2001 u37 37) 39) u40 40),(R Z6606 u40 40),(R (R u39 (R Z2001 u37 37) 39) u40 40),(R (R u39 (R Z2001 u37 37) 39) u40 40)⟩,⟨(R u39 Z2790 39),(R (R Z7193 u16 16) u80 80),(R u39 Z2790 39),(R u39 Z2790 39)⟩⟩,⟨⟨Z386,Z4964,Z7780,Z386⟩,⟨(R u93 Z1292 93),Z5994,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2220,Z6809,Z2220,Z2220⟩,⟨(R Z2996 u124 124),Z7352,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z547,(R (R Z5187 u60 60) u124 124),Z547,Z547⟩,⟨(R u84 Z1441 84),Z6198,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2336 45),(R (R Z6917 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3395,(R (R Z7447 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3710,Z7624,(R u65 Z62 65)⟩,⟨(R (R Z906 u17 17) u20 20),Z5509,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1639,(R Z6466 u88 88),Z1639,Z1639⟩,⟨(R u49 Z2590 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z268,Z4769,(R Z7711 u40 40),Z268⟩,⟨Z1128,(R (R Z5746 u63 63) u127 127),Z1128,Z1128⟩,⟨(R u109 Z2122 109),Z6676,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2847,Z7245,Z2847,Z2847⟩⟩,⟨⟨Z460,(R (R Z5011 u63 63) u127 127),(R Z7799 u40 40),Z460⟩,⟨Z1342,(R (R Z6042 u16 16) u80 80),Z1342,Z1342⟩,⟨Z2242,Z6837,Z2242,Z2242⟩,⟨Z3158,Z7384,Z3158,Z3158⟩⟩,⟨⟨Z567,Z5236,Z567,Z567⟩,⟨(R u29 Z1475 29),Z6260,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6946,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3460,(R (R (R Z7463 u16 16) u40 40) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3761,(R Z7650 u88 88),(R u1 Z99 1)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z5571 u63 63) u127 127),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u39 (R u36 Z1770 36) 39),Z6520,(R u39 (R u36 Z1770 36) 39),(R u39 (R u36 Z1770 36) 39)⟩,⟨(R u84 Z2667 84),(R Z7129 u40 40),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z308,(R (R Z4825 u63 63) u127 127),(R Z7742 u40 40),Z308⟩,⟨Z1169,(R (R Z5854 u60 60) u124 124),Z1169,Z1169⟩,⟨Z2164,Z6741,Z2164,Z2164⟩,⟨Z2880,Z7282,Z2880,Z2880⟩⟩,⟨⟨Z498,(R (R Z5072 u63 63) u127 127),Z7818,Z498⟩,⟨Z1368,Z6076,Z1368,Z1368⟩,⟨(R (R Z2289 u100 100) u124 124),Z6855,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3280,(R (R Z7412 u16 16) u80 80),Z3280,Z3280⟩⟩,⟨⟨Z595,(R (R Z5300 u60 60) u124 124),Z595,Z595⟩,⟨(R u93 Z1495 93),(R (R (R Z6320 u16 16) u40 40) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2472,(R Z6972 u88 88),Z2472,Z2472⟩,⟨Z3506,(R (R Z7479 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z141,Z3829,(R Z7667 u88 88),Z141⟩,⟨(R u84 Z1023 84),(R (R Z5635 u60 60) u124 124),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u36 Z1833 36),Z6566,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u38 Z2754 38),Z7154,(R u38 Z2754 38),(R u38 Z2754 38)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4898 u60 60) u124 124),Z7760,(R Z349 u103 103)⟩,⟨Z1210,Z5958,Z1210,Z1210⟩,⟨Z2185,Z6778,Z2185,Z2185⟩,⟨Z2942,Z7323,Z2942,Z2942⟩⟩,⟨⟨Z517,(R (R Z5135 u60 60) u124 124),Z7847,Z517⟩,⟨Z1402,Z6134,Z1402,Z1402⟩,⟨(R u109 Z2319 109),Z6874,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3323,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5437,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1527 93),Z6352,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2515 113),Z7002,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3568,Z7535,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3674,Z7601,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z747 u16 16),(R (R Z5496 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1590 93),(R Z6420 u40 40),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2556 113),(R Z7060 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R Z7697 u40 40),(R u65 Z232 65)⟩,⟨(R Z1091 u81 81),(R (R Z5704 u63 63) u127 127),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R Z6616 u40 40),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨Z2820,(R (R Z7198 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4972,Z7785,(R (R Z403 u80 80) u88 88)⟩,⟨Z1307,Z6002,Z1307,Z1307⟩,⟨Z2225,(R Z6820 u88 88),Z2225,Z2225⟩,⟨(R Z3023 u60 60),Z7360,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z554,(R (R Z5192 u63 63) u127 127),Z554,Z554⟩,⟨(R u84 Z1447 84),Z6210,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2356 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3417,(R (R Z7451 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3721,(R Z7634 u88 88),(R u65 Z66 65)⟩,⟨(R u84 Z921 84),Z5519,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1655 u80 80),(R Z6476 u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2604 113),(R (R Z7081 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z284,Z4799,Z7722,Z284⟩,⟨Z1140,(R (R Z5750 u60 60) u124 124),Z1140,Z1140⟩,⟨Z2138,Z6704,Z2138,Z2138⟩,⟨Z2855,Z7250,Z2855,Z2855⟩⟩,⟨⟨Z475,Z5042,(R Z7803 u40 40),Z475⟩,⟨Z1347,Z6048,Z1347,Z1347⟩,⟨(R u36 Z2247 36),Z6841,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3183,(R (R Z7398 u16 16) u80 80),Z3183,Z3183⟩⟩,⟨⟨Z574,Z5253,Z574,Z574⟩,⟨(R u29 Z1483 29),(R (R Z6294 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6951 u40 40),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3465,(R (R (R Z7467 u16 16) u40 40) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3765,(R Z7654 u88 88),(R u1 Z104 1)⟩,⟨(R u84 Z968 84),(R (R Z5580 u63 63) u127 127),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),Z6536,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,⟨(R u113 Z2713 113),(R Z7137 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z317,(R (R Z4846 u60 60) u124 124),(R Z7746 u40 40),Z317⟩,⟨Z1191,(R (R Z5862 u63 63) u127 127),Z1191,Z1191⟩,⟨Z2171,(R Z6752 u88 88),Z2171,Z2171⟩,⟨(R Z2890 u88 88),(R (R Z7296 u16 16) u80 80),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z502,(R (R Z5099 u60 60) u124 124),Z7823,Z502⟩,⟨Z1381,Z6084,Z1381,Z1381⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z6859 u40 40),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3306,(R (R Z7416 u16 16) u80 80),Z3306,Z3306⟩⟩,⟨⟨Z605,(R (R Z5309 u63 63) u127 127),Z605,Z605⟩,⟨(R u93 Z1499 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2482,(R Z6976 u88 88),Z2482,Z2482⟩,⟨Z3533,(R (R Z7485 u16 16) u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3847,(R Z7671 u88 88),(R Z162 u20 20)⟩,⟨(R u84 Z1030 84),(R (R Z5647 u60 60) u124 124),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u109 Z1917 109),Z6576,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2769,Z7164,Z2769,Z2769⟩⟩,⟨⟨Z353,(R (R (R (R Z4902 u60 60) u63 63) u124 124) u127 127),Z7767,Z353⟩,⟨Z1217,(R (R Z5970 u16 16) u80 80),Z1217,Z1217⟩,⟨Z2189,(R (R Z6783 u16 16) u80 80),Z2189,Z2189⟩,⟨(R Z2967 u60 60),(R Z7333 u88 88),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z524,Z5144,Z524,Z524⟩,⟨Z1408,Z6146,Z1408,Z1408⟩,⟨(R u109 Z2323 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3335,(R (R Z7434 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5442 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),Z6362,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2524 49),Z7008,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3581,Z7556,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3680,(R Z7607 u40 40),(R u1 Z38 1)⟩,⟨(R Z771 u80 80),(R (R Z5500 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1606,Z6434,Z1606,Z1606⟩,⟨Z2575,(R (R Z7069 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z247,(R (R Z4748 u60 60) u124 124),Z7703,Z247⟩,⟨Z1108,Z5734,Z1108,Z1108⟩,⟨(R (R Z2082 u100 100) u102 102),Z6632,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7227 u88 88),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4980,Z7790,(R u65 Z434 65)⟩,⟨Z1323,Z6014,Z1323,Z1323⟩,⟨Z2232,(R Z6824 u88 88),Z2232,Z2232⟩,⟨(R (R Z3047 u124 124) u127 127),Z7367,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z558,Z5218,Z558,Z558⟩,⟨(R u84 Z1456 84),(R (R Z6235 u16 16) u80 80),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2362 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3433,(R (R Z7455 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R Z7641 u88 88),(R u65 Z70 65)⟩,⟨(R u84 Z925 84),(R (R Z5529 u60 60) u124 124),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1712,(R Z6492 u88 88),Z1712,Z1712⟩,⟨(R u113 Z2614 113),(R Z7108 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z294,(R (R Z4810 u60 60) u124 124),Z7734,Z294⟩,⟨(R Z1145 u88 88),(R (R Z5842 u63 63) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2152,Z6721,Z2152,Z2152⟩,⟨Z2867,Z7259,Z2867,Z2867⟩⟩,⟨⟨Z486,(R (R Z5051 u60 60) u124 124),(R Z7807 u40 40),Z486⟩,⟨Z1354,Z6062,Z1354,Z1354⟩,⟨Z2255,Z6845,Z2255,Z2255⟩,⟨Z3205,(R (R Z7402 u16 16) u80 80),Z3205,Z3205⟩⟩,⟨⟨Z581,(R (R Z5257 u63 63) u127 127),Z581,Z581⟩,⟨(R u93 Z1487 93),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6958,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3491,(R (R Z7471 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3793,(R Z7659 u88 88),(R u65 Z118 65)⟩,⟨(R u84 Z972 84),(R (R Z5586 u63 63) u127 127),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6544,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2731,Z7144,Z2731,Z2731⟩⟩,⟨⟨Z329,(R (R Z4856 u60 60) u124 124),Z7750,Z329⟩,⟨(R Z1197 u88 88),(R (R (R (R Z5867 u60 60) u63 63) u124 124) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2176,Z6759,Z2176,Z2176⟩,⟨(R u49 Z2895 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z506,(R (R Z5112 u60 60) u124 124),Z7828,Z506⟩,⟨Z1390,Z6094,Z1390,Z1390⟩,⟨(R u45 Z2302 45),Z6863,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7422 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z612 u80 80),Z5418,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1503 29),(R (R Z6336 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2486 u80 80),Z6982,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3545,(R Z7505 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z178,Z3855,(R Z7675 u88 88),Z178⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R (R (R Z5651 u60 60) u63 63) u124 124) u127 127),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R (R u38 (R Z1945 u37 37) 38) u40 40),Z6586,(R (R u38 (R Z1945 u37 37) 38) u40 40),(R (R u38 (R Z1945 u37 37) 38) u40 40)⟩,⟨Z2778,(R Z7176 u88 88),Z2778,Z2778⟩⟩,⟨⟨Z365,(R (R Z4918 u60 60) u124 124),(R Z7772 u40 40),Z365⟩,⟨(R Z1226 u20 20),Z5980,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2203,(R (R Z6787 u16 16) u80 80),Z2203,Z2203⟩,⟨Z2982,(R Z7339 u88 88),Z2982,Z2982⟩⟩,⟨⟨Z536,Z5172,Z536,Z536⟩,⟨Z1412,Z6167,Z1412,Z1412⟩,⟨(R u109 Z2328 109),Z6894,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3352,(R (R Z7438 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z695 u16 16),Z5452,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1535 93),Z6376,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2528 49),(R Z7014 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3595,(R Z7567 u88 88),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3617,(R Z7580 u40 40),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z719 u80 80),Z5462,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1556 29),Z6392,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2549 113),Z7023,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z194,Z3873,(R Z7681 u88 88),Z194⟩,⟨(R u29 Z1044 29),(R (R Z5662 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1996 39),Z6600,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2785 u102 102),(R (R (R Z7190 u16 16) u80 80) u88 88),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4952,Z7777,(R (R Z378 u16 16) u40 40)⟩,⟨(R u93 Z1281 93),Z5988,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2217,(R (R Z6792 u16 16) u80 80),Z2217,Z2217⟩,⟨(R Z2993 u124 124),(R Z7345 u40 40),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z544,(R (R Z5180 u60 60) u124 124),Z544,Z544⟩,⟨Z1425,(R Z6188 u88 88),Z1425,Z1425⟩,⟨(R u45 Z2333 45),(R Z6905 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3382,(R (R Z7444 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3697,Z7613,(R u1 Z43 1)⟩,⟨Z883,(R (R Z5506 u60 60) u124 124),Z883,Z883⟩,⟨(R Z1630 u16 16),(R Z6458 u88 88),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2586 49),(R (R (R Z7074 u16 16) u40 40) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u38 Z265 38),Z4761,(R Z7708 u40 40),(R u38 Z265 38)⟩,⟨Z1119,(R (R Z5740 u60 60) u124 124),Z1119,Z1119⟩,⟨(R u109 Z2115 109),Z6652,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2842,Z7241,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5001 u63 63) u127 127),Z7795,(R u65 Z452 65)⟩,⟨Z1330,Z6034,Z1330,Z1330⟩,⟨Z2239,Z6830,Z2239,Z2239⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7376 u40 40),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z563,Z5231,Z563,Z563⟩,⟨(R u29 Z1471 29),Z6254,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2386 45),(R (R Z6941 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3455,(R (R Z7460 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,(R Z7647 u88 88),(R u1 Z90 1)⟩,⟨Z936,(R (R Z5541 u63 63) u127 127),Z936,Z936⟩,⟨(R (R Z1762 u97 97) u100 100),(R Z6502 u40 40),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨Z2628,Z7123,Z2628,Z2628⟩⟩,⟨⟨(R Z299 u102 102),Z4822,Z7739,(R Z299 u102 102)⟩,⟨Z1155,(R (R Z5850 u60 60) u124 124),Z1155,Z1155⟩,⟨Z2160,(R (R Z6733 u16 16) u80 80),Z2160,Z2160⟩,⟨Z2874,(R Z7269 u40 40),Z2874,Z2874⟩⟩,⟨⟨Z495,(R (R Z5056 u63 63) u127 127),(R Z7814 u40 40),Z495⟩,⟨Z1359,(R Z6070 u40 40),Z1359,Z1359⟩,⟨Z2272,Z6851,Z2272,Z2272⟩,⟨Z3264,(R (R Z7409 u16 16) u80 80),Z3264,Z3264⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z5295 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2466,Z6968,Z2466,Z2466⟩,⟨Z3501,(R (R Z7476 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R (R Z7664 u40 40) u88 88),(R u65 Z129 65)⟩,⟨(R u84 Z1017 84),Z5606,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u36 Z1827 36),Z6558,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2749,(R Z7151 u40 40),Z2749,Z2749⟩⟩,⟨⟨Z343,(R (R Z4891 u60 60) u124 124),Z7755,Z343⟩,⟨Z1204,(R (R (R (R Z5872 u60 60) u63 63) u124 124) u127 127),Z1204,Z1204⟩,⟨Z2182,Z6768,Z2182,Z2182⟩,⟨(R u113 Z2933 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z511,(R (R Z5124 u60 60) u124 124),Z7839,Z511⟩,⟨Z1395,(R Z6122 u88 88),Z1395,Z1395⟩,⟨(R u109 Z2316 109),Z6869,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3319,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z5430 u63 63) u127 127),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z6346 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2508 113),Z6995,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3563,Z7532,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3653,Z7594,(R u65 Z24 65)⟩,⟨Z724,Z5492,Z724,Z724⟩,⟨(R u93 Z1580 93),Z6412,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2553 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3877,Z7692,(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),(R (R Z5695 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u39 Z2002 39) u40 40),(R Z6608 u40 40),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨(R u39 Z2797 39),(R (R (R Z7194 u16 16) u40 40) u80 80),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z392,(R (R Z4965 u63 63) u127 127),Z7781,Z392⟩,⟨(R u93 Z1293 93),Z5996,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2222,(R Z6810 u40 40),Z2222,Z2222⟩,⟨(R Z2998 u124 124),Z7353,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z548,(R (R Z5189 u63 63) u127 127),Z548,Z548⟩,⟨Z1442,Z6200,Z1442,Z1442⟩,⟨(R u45 (R u38 Z2337 38) 45),(R Z6920 u88 88),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,⟨Z3397,(R (R Z7448 u16 16) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,Z7626,(R u65 Z63 65)⟩,⟨(R (R Z907 u17 17) u20 20),Z5510,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1645,(R Z6468 u88 88),Z1645,Z1645⟩,⟨(R u49 Z2591 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z275,Z4773,Z7713,Z275⟩,⟨Z1131,(R (R Z5747 u60 60) u124 124),Z1131,Z1131⟩,⟨(R u109 Z2128 109),Z6680,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2849,Z7247,Z2849,Z2849⟩⟩,⟨⟨Z465,Z5038,(R Z7800 u40 40),Z465⟩,⟨Z1343,(R (R Z6043 u16 16) u80 80),Z1343,Z1343⟩,⟨Z2243,Z6838,Z2243,Z2243⟩,⟨Z3169,Z7386,Z3169,Z3169⟩⟩,⟨⟨Z568,(R (R Z5244 u60 60) u124 124),Z568,Z568⟩,⟨(R u29 Z1476 29),(R Z6262 u40 40),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2409 109),Z6948,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3462,(R (R (R Z7464 u16 16) u40 40) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3762,(R Z7651 u88 88),(R u1 Z100 1)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z5574 u60 60) u124 124),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u39 (R u36 Z1771 36) 39),Z6524,(R u39 (R u36 Z1771 36) 39),(R u39 (R u36 Z1771 36) 39)⟩,⟨(R (R Z2675 u100 100) u124 124),Z7130,(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨(R u39 Z309 39),Z4831,(R Z7743 u40 40),(R u39 Z309 39)⟩,⟨Z1172,(R (R Z5859 u63 63) u127 127),Z1172,Z1172⟩,⟨Z2165,Z6742,Z2165,Z2165⟩,⟨Z2883,(R (R Z7293 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨Z499,Z5088,Z7820,Z499⟩,⟨Z1369,Z6078,Z1369,Z1369⟩,⟨(R Z2290 u100 100),(R Z6856 u40 40),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3284,(R (R Z7413 u16 16) u80 80),Z3284,Z3284⟩⟩,⟨⟨Z599,(R (R Z5302 u63 63) u127 127),Z599,Z599⟩,⟨(R u93 Z1496 93),(R (R Z6322 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2473,(R Z6973 u88 88),Z2473,Z2473⟩,⟨Z3527,(R (R Z7481 u16 16) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3830,(R Z7668 u88 88),(R u36 Z150 36)⟩,⟨(R u84 Z1024 84),Z5636,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u36 Z1834 36),(R Z6570 u40 40),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2756,Z7156,Z2756,Z2756⟩⟩,⟨⟨(R Z350 u103 103),Z4899,Z7762,(R Z350 u103 103)⟩,⟨Z1211,Z5960,Z1211,Z1211⟩,⟨Z2186,(R (R Z6779 u16 16) u80 80),Z2186,Z2186⟩,⟨Z2946,(R Z7324 u40 40),Z2946,Z2946⟩⟩,⟨⟨Z518,Z5136,Z518,Z518⟩,⟨Z1405,(R Z6138 u40 40),Z1405,Z1405⟩,⟨(R u109 Z2320 109),Z6875,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3325,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5439,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1528 93),(R Z6356 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7003,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3569,Z7538,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3675,Z7604,Z35⟩,⟨(R Z748 u16 16),Z5497,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1591 93),Z6424,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2557 113),Z7061,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4733,Z7698,(R u65 Z233 65)⟩,⟨Z1095,(R (R Z5705 u60 60) u124 124),Z1095,Z1095⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),(R Z6618 u40 40),(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z7199 u16 16) u80 80),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4976 u60 60) u124 124),Z7786,(R (R Z404 u80 80) u88 88)⟩,⟨Z1315,Z6004,Z1315,Z1315⟩,⟨Z2229,(R (R Z6821 u40 40) u88 88),Z2229,Z2229⟩,⟨Z3041,(R Z7362 u40 40),Z3041,Z3041⟩⟩,⟨⟨Z555,Z5208,Z555,Z555⟩,⟨(R u84 Z1450 84),Z6224,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2358 109),(R (R Z6933 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3422,(R (R Z7452 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3725,(R (R Z7635 u40 40) u88 88),(R u65 Z67 65)⟩,⟨(R u84 Z922 84),(R (R Z5520 u63 63) u127 127),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6478 u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2605 113),(R Z7099 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z285,Z4802,Z7726,Z285⟩,⟨(R Z1142 u88 88),(R (R (R (R Z5751 u60 60) u63 63) u124 124) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2146,Z6714,Z2146,Z2146⟩,⟨Z2858,Z7251,Z2858,Z2858⟩⟩,⟨⟨Z478,(R (R Z5044 u60 60) u124 124),(R Z7804 u40 40),Z478⟩,⟨Z1348,Z6050,Z1348,Z1348⟩,⟨Z2249,Z6842,Z2249,Z2249⟩,⟨Z3195,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z575,Z5254,Z575,Z575⟩,⟨(R u93 Z1484 93),(R (R Z6296 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,Z6952,Z2435,Z2435⟩,⟨Z3467,(R (R Z7468 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3767,(R Z7655 u88 88),(R u65 Z115 65)⟩,⟨(R u84 Z969 84),(R (R Z5581 u60 60) u124 124),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),(R Z6538 u40 40),(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨(R u113 Z2714 113),Z7138,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u39 Z320 39),Z4847,(R Z7747 u40 40),(R u39 Z320 39)⟩,⟨Z1193,(R (R Z5863 u60 60) u124 124),Z1193,Z1193⟩,⟨Z2172,Z6753,Z2172,Z2172⟩,⟨(R Z2891 u88 88),(R (R Z7297 u16 16) u80 80),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z503,Z5100,Z7824,Z503⟩,⟨Z1383,Z6086,Z1383,Z1383⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z6860 u40 40),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3310,(R (R Z7418 u16 16) u80 80),Z3310,Z3310⟩⟩,⟨⟨Z606,(R (R Z5310 u60 60) u124 124),Z606,Z606⟩,⟨Z1500,(R (R Z6330 u16 16) u80 80),Z1500,Z1500⟩,⟨(R Z2483 u80 80),(R Z6977 u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3534,(R (R Z7486 u16 16) u80 80),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z172,Z3850,(R Z7672 u88 88),Z172⟩,⟨(R u84 Z1031 84),Z5648,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R (R (R Z1920 u97 97) u102 102) u103 103),Z6578,(R (R (R Z1920 u97 97) u102 102) u103 103),(R (R (R Z1920 u97 97) u102 102) u103 103)⟩,⟨Z2771,Z7166,Z2771,Z2771⟩⟩,⟨⟨Z354,(R (R Z4903 u63 63) u127 127),(R Z7769 u40 40),Z354⟩,⟨Z1221,(R (R Z5972 u16 16) u80 80),Z1221,Z1221⟩,⟨Z2197,(R (R Z6784 u16 16) u80 80),Z2197,Z2197⟩,⟨(R Z2970 u60 60),(R (R Z7335 u40 40) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z525,(R (R Z5145 u60 60) u124 124),Z525,Z525⟩,⟨Z1409,Z6154,Z1409,Z1409⟩,⟨(R u109 Z2324 109),Z6887,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3337,(R (R Z7435 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z671,Z5443,Z671,Z671⟩,⟨(R u93 Z1532 93),Z6364,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2525 49),(R Z7009 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3582,Z7558,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3682,(R Z7608 u40 40),(R u1 Z39 1)⟩,⟨(R Z772 u80 80),Z5501,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1624,Z6440,Z1624,Z1624⟩,⟨(R u49 Z2576 49),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4750 u63 63) u127 127),Z7704,(R u38 Z256 38)⟩,⟨Z1111,(R (R Z5735 u60 60) u124 124),Z1111,Z1111⟩,⟨Z2083,Z6636,Z2083,Z2083⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7228 u88 88),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4988 u60 60) u124 124),Z7791,(R u65 Z440 65)⟩,⟨Z1324,Z6016,Z1324,Z1324⟩,⟨Z2235,(R Z6825 u88 88),Z2235,Z2235⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7370 u40 40),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z559,(R (R Z5219 u60 60) u124 124),Z559,Z559⟩,⟨(R Z1462 u124 124),(R (R Z6236 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2365 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3434,(R (R Z7456 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R Z7643 u88 88),(R u65 Z71 65)⟩,⟨Z926,(R (R Z5531 u63 63) u127 127),Z926,Z926⟩,⟨(R u38 (R u36 Z1723 36) 38),Z6494,(R u38 (R u36 Z1723 36) 38),(R u38 (R u36 Z1723 36) 38)⟩,⟨(R u113 Z2615 113),(R (R Z7110 u40 40) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4811,Z7735,(R Z295 u102 102)⟩,⟨Z1146,(R (R Z5844 u60 60) u124 124),Z1146,Z1146⟩,⟨Z2156,Z6722,Z2156,Z2156⟩,⟨Z2868,Z7264,Z2868,Z2868⟩⟩,⟨⟨Z488,Z5052,(R Z7808 u40 40),Z488⟩,⟨Z1355,Z6063,Z1355,Z1355⟩,⟨(R u36 Z2257 36),Z6847,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3206,(R (R (R Z7403 u16 16) u40 40) u80 80),Z3206,Z3206⟩⟩,⟨⟨Z585,Z5264,Z585,Z585⟩,⟨(R u93 Z1488 93),(R (R Z6306 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2458 u16 16),Z6961,(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3493,(R (R Z7472 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3794,(R (R Z7660 u40 40) u88 88),(R u65 Z125 65)⟩,⟨Z979,(R (R Z5595 u60 60) u124 124),Z979,Z979⟩,⟨(R u36 Z1820 36),Z6546,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2734,(R Z7145 u40 40),Z2734,Z2734⟩⟩,⟨⟨Z331,(R (R Z4858 u63 63) u127 127),Z7751,Z331⟩,⟨(R Z1198 u88 88),(R (R Z5868 u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2177,Z6763,Z2177,Z2177⟩,⟨(R u49 Z2901 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z507,Z5113,Z7829,Z507⟩,⟨Z1391,(R (R Z6110 u16 16) u80 80),Z1391,Z1391⟩,⟨(R u45 (R Z2312 u37 37) 45),Z6864,(R u45 (R Z2312 u37 37) 45),(R u45 (R Z2312 u37 37) 45)⟩,⟨(R Z3314 u127 127),(R (R (R Z7423 u16 16) u80 80) u88 88),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R Z613 u80 80),Z5420,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1504 29),(R (R Z6340 u16 16) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2487 u80 80),Z6987,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3546,(R Z7509 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3857,(R Z7676 u88 88),(R u84 Z179 84)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z5652 u63 63) u127 127),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R (R u38 (R Z1946 u37 37) 38) u40 40),Z6587,(R (R u38 (R Z1946 u37 37) 38) u40 40),(R (R u38 (R Z1946 u37 37) 38) u40 40)⟩,⟨(R Z2781 u102 102),Z7177,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R Z374 u16 16),Z4919,(R Z7773 u40 40),(R Z374 u16 16)⟩,⟨Z1254,(R Z5981 u88 88),Z1254,Z1254⟩,⟨Z2204,(R (R Z6788 u16 16) u80 80),Z2204,Z2204⟩,⟨Z2989,(R Z7340 u88 88),Z2989,Z2989⟩⟩,⟨⟨Z539,Z5174,Z539,Z539⟩,⟨Z1413,(R (R Z6174 u16 16) u80 80),Z1413,Z1413⟩,⟨Z2329,Z6896,Z2329,Z2329⟩,⟨Z3355,(R (R Z7439 u16 16) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z696,(R (R Z5453 u63 63) u127 127),Z696,Z696⟩,⟨(R u93 Z1536 93),Z6378,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2529 49),Z7016,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3613,(R Z7568 u88 88),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3618,Z7583,(R u65 Z19 65)⟩,⟨(R Z720 u80 80),(R (R Z5463 u63 63) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1564 29),(R Z6404 u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2550 113),Z7028,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3874,(R Z7684 u88 88),(R u1 Z195 1)⟩,⟨(R u93 Z1070 93),(R (R Z5690 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u39 (R Z1998 u37 37) 39) u40 40),(R Z6602 u40 40),(R (R u39 (R Z1998 u37 37) 39) u40 40),(R (R u39 (R Z1998 u37 37) 39) u40 40)⟩,⟨(R Z2786 u102 102),(R (R Z7191 u16 16) u80 80),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z380,Z4962,Z7778,Z380⟩,⟨(R u93 Z1286 93),Z5990,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2218,Z6801,Z2218,Z2218⟩,⟨(R Z2994 u124 124),Z7346,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z545,Z5181,Z545,Z545⟩,⟨(R (R Z1437 u20 20) u60 60),Z6192,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 (R u38 Z2334 38) 45),Z6907,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨Z3392,(R (R (R Z7445 u16 16) u40 40) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3707,Z7616,(R u1 Z44 1)⟩,⟨(R (R Z904 u17 17) u20 20),(R (R (R (R Z5507 u60 60) u63 63) u124 124) u127 127),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R Z1631 u16 16),(R Z6460 u88 88),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2587 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u38 Z266 38),(R (R Z4765 u60 60) u124 124),(R Z7709 u40 40),(R u38 Z266 38)⟩,⟨Z1120,Z5741,Z1120,Z1120⟩,⟨(R u109 Z2116 109),Z6656,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2844,Z7242,Z2844,Z2844⟩⟩,⟨⟨Z455,Z5005,(R Z7797 u40 40),Z455⟩,⟨Z1335,Z6036,Z1335,Z1335⟩,⟨Z2240,(R Z6831 u40 40),Z2240,Z2240⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7377,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z564,(R (R Z5232 u60 60) u124 124),Z564,Z564⟩,⟨(R u29 Z1473 29),Z6256,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6944 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3456,(R (R (R Z7461 u16 16) u40 40) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R Z7648 u88 88),(R u1 Z91 1)⟩,⟨(R (R Z957 u17 17) u20 20),Z5568,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R (R Z1763 u97 97) u102 102),Z6508,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R (R Z2650 u20 20) u60 60),Z7127,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z300,(R (R Z4823 u60 60) u124 124),Z7740,Z300⟩,⟨Z1158,(R (R (R (R Z5851 u60 60) u63 63) u124 124) u127 127),Z1158,Z1158⟩,⟨Z2161,(R Z6736 u88 88),Z2161,Z2161⟩,⟨Z2877,(R Z7271 u40 40),Z2877,Z2877⟩⟩,⟨⟨Z496,Z5058,(R Z7816 u40 40),Z496⟩,⟨Z1360,(R Z6072 u40 40),Z1360,Z1360⟩,⟨Z2275,Z6852,Z2275,Z2275⟩,⟨Z3278,(R (R Z7410 u16 16) u80 80),Z3278,Z3278⟩⟩,⟨⟨Z593,(R (R Z5297 u63 63) u127 127),Z593,Z593⟩,⟨(R u93 Z1493 93),(R (R Z6316 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2467,Z6970,Z2467,Z2467⟩,⟨Z3503,(R (R Z7477 u16 16) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3826,(R (R Z7665 u40 40) u88 88),(R u65 Z130 65)⟩,⟨(R u84 Z1018 84),(R (R Z5607 u63 63) u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u36 Z1828 36),Z6560,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u38 Z2750 38),Z7152,(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨Z347,(R (R Z4895 u60 60) u124 124),Z7758,Z347⟩,⟨Z1205,Z5954,Z1205,Z1205⟩,⟨Z2183,Z6770,Z2183,Z2183⟩,⟨(R u113 Z2934 113),(R (R Z7306 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z512,(R (R Z5126 u63 63) u127 127),Z7841,Z512⟩,⟨Z1396,Z6130,Z1396,Z1396⟩,⟨(R u109 Z2317 109),Z6870,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3320,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5432,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1509 29),(R (R Z6347 u16 16) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2511 113),Z6996,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3564,Z7533,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3671,(R Z7597 u40 40),(R u65 Z25 65)⟩,⟨(R Z745 u16 16),(R (R Z5493 u63 63) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1581 93),Z6414,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2554 113),(R Z7056 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3878,Z7694,(R u65 Z226 65)⟩,⟨(R u93 Z1083 93),(R (R Z5697 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2076,(R Z6612 u40 40),Z2076,Z2076⟩,⟨(R Z2809 u63 63),(R (R Z7195 u16 16) u80 80),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4966,Z7782,(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1299 93),(R Z5998 u40 40),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2223,Z6814,Z2223,Z2223⟩,⟨Z2999,(R Z7354 u40 40),Z2999,Z2999⟩⟩,⟨⟨Z550,(R (R Z5190 u60 60) u124 124),Z550,Z550⟩,⟨(R u84 Z1444 84),(R Z6202 u40 40),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 (R u38 Z2338 38) 45),Z6922,(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨Z3399,(R (R Z7449 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,Z7629,(R u65 Z64 65)⟩,⟨(R Z908 u17 17),Z5514,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6470 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2602 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z276,(R (R Z4781 u60 60) u124 124),Z7716,Z276⟩,⟨Z1138,Z5748,Z1138,Z1138⟩,⟨(R Z2133 u97 97),Z6692,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2851,Z7248,Z2851,Z2851⟩⟩,⟨⟨Z471,(R (R Z5039 u60 60) u124 124),(R Z7801 u40 40),Z471⟩,⟨Z1344,(R (R Z6044 u16 16) u80 80),Z1344,Z1344⟩,⟨(R u36 Z2244 36),Z6839,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3181,Z7394,Z3181,Z3181⟩⟩,⟨⟨Z569,Z5245,Z569,Z569⟩,⟨(R u29 Z1480 29),Z6270,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2412 109),Z6949,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3463,(R (R (R Z7465 u16 16) u40 40) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3763,(R (R Z7652 u40 40) u88 88),(R u1 Z102 1)⟩,⟨(R Z962 u17 17),(R (R Z5576 u63 63) u127 127),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u36 Z1774 36),Z6532,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2682 49),Z7131,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4835 u60 60) u124 124),(R Z7744 u40 40),(R u39 Z310 39)⟩,⟨Z1186,(R (R Z5860 u60 60) u124 124),Z1186,Z1186⟩,⟨Z2166,Z6748,Z2166,Z2166⟩,⟨(R Z2888 u88 88),(R (R Z7294 u16 16) u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z500,Z5089,Z7821,Z500⟩,⟨Z1370,Z6080,Z1370,Z1370⟩,⟨(R Z2291 u124 124),(R Z6857 u40 40),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3304,(R (R Z7414 u16 16) u80 80),Z3304,Z3304⟩⟩,⟨⟨Z600,(R (R Z5307 u60 60) u124 124),Z600,Z600⟩,⟨(R u93 Z1497 93),(R (R Z6324 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2475,(R (R Z6974 u40 40) u88 88),Z2475,Z2475⟩,⟨Z3528,(R (R Z7482 u16 16) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z152,Z3842,(R Z7669 u88 88),Z152⟩,⟨(R u84 Z1025 84),(R (R Z5640 u60 60) u124 124),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u36 Z1838 36),(R Z6572 u40 40),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2762,Z7159,Z2762,Z2762⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4900 u63 63) u127 127),Z7763,(R Z351 u103 103)⟩,⟨Z1215,Z5962,Z1215,Z1215⟩,⟨Z2187,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2187,Z2187⟩,⟨Z2952,Z7325,Z2952,Z2952⟩⟩,⟨⟨Z519,(R (R Z5137 u63 63) u127 127),Z519,Z519⟩,⟨Z1406,(R Z6140 u40 40),Z1406,Z1406⟩,⟨(R u109 Z2321 109),Z6877,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3331,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3331,Z3331⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5440 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1529 93),Z6358,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2522,Z7004,Z2522,Z2522⟩,⟨Z3572,Z7547,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3677,(R Z7605 u40 40),(R u1 Z36 1)⟩,⟨Z750,(R (R Z5498 u63 63) u127 127),Z750,Z750⟩,⟨(R u93 Z1593 93),Z6426,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2558 113),Z7066,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4738,Z7699,(R u65 Z239 65)⟩,⟨Z1099,(R (R (R (R Z5706 u60 60) u63 63) u124 124) u127 127),Z1099,Z1099⟩,⟨(R (R Z2080 u102 102) u103 103),(R Z6624 u40 40),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R Z2835 u127 127),(R (R Z7200 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4977,Z7787,(R (R Z405 u80 80) u88 88)⟩,⟨Z1321,Z6008,Z1321,Z1321⟩,⟨Z2230,(R Z6822 u88 88),Z2230,Z2230⟩,⟨Z3045,Z7363,Z3045,Z3045⟩⟩,⟨⟨Z556,Z5209,Z556,Z556⟩,⟨Z1451,Z6228,Z1451,Z1451⟩,⟨(R u109 Z2359 109),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3427,(R (R (R Z7453 u16 16) u40 40) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3726,(R Z7637 u88 88),(R u65 Z68 65)⟩,⟨(R u84 Z923 84),Z5526,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6480 u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2612 113),Z7106,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z287,Z4806,Z7731,Z287⟩,⟨(R Z1143 u88 88),(R (R Z5752 u63 63) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2150,(R (R Z6716 u16 16) u80 80),Z2150,Z2150⟩,⟨(R Z2864 u40 40),(R Z7257 u40 40),(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨Z481,Z5047,(R Z7805 u40 40),Z481⟩,⟨Z1349,(R Z6056 u88 88),Z1349,Z1349⟩,⟨(R u36 Z2251 36),Z6843,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3198,(R (R Z7400 u16 16) u80 80),Z3198,Z3198⟩⟩,⟨⟨Z579,(R (R Z5255 u60 60) u124 124),Z579,Z579⟩,⟨(R u93 Z1485 93),(R (R Z6300 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2441,Z6953,Z2441,Z2441⟩,⟨Z3488,(R (R Z7469 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3769,(R Z7656 u88 88),(R u65 Z116 65)⟩,⟨(R u84 Z970 84),(R (R Z5584 u60 60) u124 124),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),(R Z6540 u40 40),(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,⟨(R u113 Z2719 113),Z7139,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z321,(R (R Z4848 u63 63) u127 127),Z7748,Z321⟩,⟨(R Z1195 u88 88),Z5864,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2174,(R Z6756 u40 40),Z2174,Z2174⟩,⟨(R Z2892 u88 88),(R (R Z7298 u16 16) u80 80),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z504,(R (R Z5101 u63 63) u127 127),Z7826,Z504⟩,⟨Z1388,Z6090,Z1388,Z1388⟩,⟨(R u45 Z2297 45),(R Z6861 u40 40),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R Z7419 u16 16) u80 80),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z607,(R (R (R (R Z5311 u60 60) u63 63) u124 124) u127 127),Z607,Z607⟩,⟨(R u29 Z1501 29),(R (R Z6334 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2484 u80 80),(R Z6979 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3536,(R (R Z7487 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3852,(R Z7673 u88 88),(R u84 Z173 84)⟩,⟨(R u84 Z1035 84),(R (R Z5649 u63 63) u127 127),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u38 Z1941 38),Z6584,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2773,Z7169,Z2773,Z2773⟩⟩,⟨⟨Z356,Z4907,(R Z7770 u40 40),Z356⟩,⟨(R Z1223 u20 20),Z5974,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2198,(R (R (R Z6785 u16 16) u40 40) u80 80),Z2198,Z2198⟩,⟨Z2978,(R Z7336 u88 88),Z2978,Z2978⟩⟩,⟨⟨Z531,Z5146,Z531,Z531⟩,⟨Z1410,Z6155,Z1410,Z1410⟩,⟨(R u109 Z2325 109),Z6891,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3339,(R (R (R Z7436 u16 16) u40 40) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z693 u16 16),Z5448,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1533 93),Z6366,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2526 49),(R Z7010 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3589,Z7560,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3684,(R Z7609 u40 40),(R u1 Z40 1)⟩,⟨(R Z773 u80 80),(R (R Z5503 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1627 u16 16),(R Z6452 u88 88),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2577 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z261,Z4751,(R Z7705 u40 40),Z261⟩,⟨Z1114,Z5736,Z1114,Z1114⟩,⟨(R u45 Z2084 45),Z6640,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7230 u40 40) u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4990 u63 63) u127 127),Z7792,(R u65 Z441 65)⟩,⟨Z1327,Z6020,Z1327,Z1327⟩,⟨Z2236,(R Z6826 u88 88),Z2236,Z2236⟩,⟨(R Z3049 u124 124),(R Z7371 u40 40),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z560,Z5220,Z560,Z560⟩,⟨(R u29 Z1468 29),Z6238,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2382,(R (R (R Z6938 u16 16) u40 40) u80 80),Z2382,Z2382⟩,⟨Z3451,(R (R Z7457 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z87,Z3738,(R (R Z7644 u40 40) u88 88),Z87⟩,⟨Z927,Z5535,Z927,Z927⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),Z6496,(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2616 113),(R Z7113 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4812 u63 63) u127 127),Z7736,(R Z296 u102 102)⟩,⟨(R Z1147 u88 88),(R (R Z5847 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2157,(R Z6723 u40 40),Z2157,Z2157⟩,⟨Z2869,(R Z7265 u40 40),Z2869,Z2869⟩⟩,⟨⟨Z489,(R (R Z5053 u63 63) u127 127),(R Z7809 u40 40),Z489⟩,⟨Z1356,Z6064,Z1356,Z1356⟩,⟨(R u36 Z2260 36),(R Z6848 u40 40),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3207,(R (R Z7404 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z5265 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z6308 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2459 u16 16) u40 40),Z6962,(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩,⟨Z3495,(R (R Z7473 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3800,(R (R Z7661 u40 40) u88 88),(R u65 Z126 65)⟩,⟨Z980,(R (R Z5597 u63 63) u127 127),Z980,Z980⟩,⟨(R u36 Z1821 36),Z6552,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u38 Z2737 38),(R Z7146 u40 40),(R u38 Z2737 38),(R u38 Z2737 38)⟩⟩,⟨⟨Z332,(R (R Z4886 u60 60) u124 124),Z7752,Z332⟩,⟨(R Z1199 u88 88),(R (R Z5869 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2178,(R (R Z6764 u16 16) u80 80),Z2178,Z2178⟩,⟨(R u113 Z2921 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z508,(R (R Z5114 u63 63) u127 127),Z7830,Z508⟩,⟨Z1392,(R (R Z6111 u16 16) u80 80),Z1392,Z1392⟩,⟨(R u109 Z2313 109),Z6865,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R (R Z7424 u16 16) u80 80) u88 88),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z614 u80 80),Z5424,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z6342 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6992,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨Z3547,Z7517,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3861,(R Z7677 u88 88),(R u84 Z181 84)⟩,⟨(R u84 Z1039 84),Z5659,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R (R u38 (R Z1947 u37 37) 38) u40 40),Z6588,(R (R u38 (R Z1947 u37 37) 38) u40 40),(R (R u38 (R Z1947 u37 37) 38) u40 40)⟩,⟨Z2782,Z7181,Z2782,Z2782⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z4920 u63 63) u127 127),(R Z7774 u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u29 Z1255 29),(R Z5982 u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2209,(R (R Z6789 u16 16) u80 80),Z2209,Z2209⟩,⟨Z2990,(R Z7341 u88 88),Z2990,Z2990⟩⟩,⟨⟨Z541,(R (R Z5175 u60 60) u124 124),Z541,Z541⟩,⟨Z1414,Z6178,Z1414,Z1414⟩,⟨(R u45 Z2330 45),Z6898,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3357,(R (R Z7441 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z714,Z5457,Z714,Z714⟩,⟨Z1553,Z6382,Z1553,Z1553⟩,⟨(R u49 Z2530 49),Z7017,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3614,(R (R Z7570 u40 40) u88 88),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3619,Z7587,(R u65 Z20 65)⟩,⟨(R Z721 u80 80),Z5490,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1565 29),Z6408,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2551 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3875,Z7688,(R u1 Z206 1)⟩,⟨(R u93 Z1076 93),(R (R Z5692 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u39 (R Z1999 u37 37) 39) u40 40),(R Z6604 u40 40),(R (R u39 (R Z1999 u37 37) 39) u40 40),(R (R u39 (R Z1999 u37 37) 39) u40 40)⟩,⟨Z2787,(R (R Z7192 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z383,(R (R Z4963 u60 60) u124 124),Z7779,Z383⟩,⟨(R u93 Z1287 93),Z5992,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2219,(R Z6806 u88 88),Z2219,Z2219⟩,⟨(R Z2995 u124 124),Z7351,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z546,(R (R Z5182 u63 63) u127 127),Z546,Z546⟩,⟨Z1440,Z6194,Z1440,Z1440⟩,⟨(R u45 Z2335 45),Z6908,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3393,(R (R Z7446 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,Z7622,(R u1 Z45 1)⟩,⟨(R (R Z905 u17 17) u20 20),(R (R Z5508 u63 63) u127 127),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R Z1632 u16 16),(R (R Z6464 u40 40) u88 88),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2588 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4767 u63 63) u127 127),(R Z7710 u40 40),(R u38 Z267 38)⟩,⟨Z1127,(R (R Z5742 u63 63) u127 127),Z1127,Z1127⟩,⟨(R u109 Z2121 109),Z6658,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2845,Z7244,Z2845,Z2845⟩⟩,⟨⟨Z459,(R (R Z5009 u60 60) u124 124),(R Z7798 u40 40),Z459⟩,⟨Z1336,Z6038,Z1336,Z1336⟩,⟨Z2241,Z6832,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7380,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z565,(R (R Z5234 u63 63) u127 127),Z565,Z565⟩,⟨(R u29 Z1474 29),Z6258,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2395 45),(R (R Z6945 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3458,(R (R (R Z7462 u16 16) u40 40) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,(R Z7649 u88 88),(R u1 Z92 1)⟩,⟨(R (R Z958 u17 17) u20 20),(R (R Z5569 u60 60) u124 124),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1765,Z6512,Z1765,Z1765⟩,⟨(R u84 Z2661 84),Z7128,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z303,Z4824,(R Z7741 u40 40),Z303⟩,⟨Z1167,(R (R Z5852 u63 63) u127 127),Z1167,Z1167⟩,⟨Z2162,Z6738,Z2162,Z2162⟩,⟨Z2878,Z7272,Z2878,Z2878⟩⟩,⟨⟨Z497,(R (R Z5070 u60 60) u124 124),(R Z7817 u40 40),Z497⟩,⟨Z1362,Z6074,Z1362,Z1362⟩,⟨Z2281,Z6853,Z2281,Z2281⟩,⟨Z3279,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3279,Z3279⟩⟩,⟨⟨Z594,Z5298,Z594,Z594⟩,⟨(R u93 Z1494 93),(R (R (R Z6318 u16 16) u40 40) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2469,(R Z6971 u88 88),Z2469,Z2469⟩,⟨Z3505,(R (R Z7478 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z139,Z3827,(R (R Z7666 u40 40) u88 88),Z139⟩,⟨(R u84 Z1019 84),Z5632,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u36 Z1832 36),Z6564,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u38 Z2751 38),Z7153,(R u38 Z2751 38),(R u38 Z2751 38)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4897 u63 63) u127 127),Z7759,(R Z348 u103 103)⟩,⟨Z1209,Z5956,Z1209,Z1209⟩,⟨Z2184,Z6772,Z2184,Z2184⟩,⟨(R u113 Z2939 113),(R Z7320 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z513,Z5127,Z7845,Z513⟩,⟨Z1400,Z6132,Z1400,Z1400⟩,⟨(R u109 Z2318 109),Z6873,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3321,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5436,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1510 29),(R (R Z6348 u16 16) u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2512 113),(R Z7001 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3566,Z7534,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,Z7598,(R u65 Z28 65)⟩,⟨(R Z746 u16 16),Z5495,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1582 93),Z6416,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2555 113),Z7059,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3879,Z7696,(R u65 Z227 65)⟩,⟨(R u93 Z1088 93),(R (R Z5702 u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),(R Z6614 u40 40),(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨Z2817,(R (R Z7197 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨(R Z402 u88 88),Z4967,Z7783,(R Z402 u88 88)⟩,⟨(R Z1304 u81 81),(R Z6000 u40 40),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2224,(R Z6819 u88 88),Z2224,Z2224⟩,⟨(R (R Z3020 u60 60) u63 63),Z7355,(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨Z551,(R (R (R (R Z5191 u60 60) u63 63) u124 124) u127 127),Z551,Z551⟩,⟨Z1445,Z6208,Z1445,Z1445⟩,⟨(R u45 Z2339 45),Z6925,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3413,(R (R Z7450 u16 16) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R Z7633 u88 88),(R u65 Z65 65)⟩,⟨(R u84 Z920 84),(R (R Z5518 u60 60) u124 124),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1654 u88 88),(R Z6472 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2603 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z281,(R (R Z4783 u63 63) u127 127),Z7719,Z281⟩,⟨Z1139,(R (R Z5749 u63 63) u127 127),Z1139,Z1139⟩,⟨Z2136,Z6700,Z2136,Z2136⟩,⟨Z2853,(R Z7249 u40 40),Z2853,Z2853⟩⟩,⟨⟨Z472,(R (R Z5041 u63 63) u127 127),(R Z7802 u40 40),Z472⟩,⟨Z1345,Z6046,Z1345,Z1345⟩,⟨Z2246,(R Z6840 u40 40),Z2246,Z2246⟩,⟨Z3182,Z7395,Z3182,Z3182⟩⟩,⟨⟨Z573,(R (R Z5246 u63 63) u127 127),Z573,Z573⟩,⟨(R u29 Z1481 29),Z6280,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2421 109),Z6950,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3464,(R (R (R Z7466 u16 16) u40 40) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3764,(R Z7653 u88 88),(R u1 Z103 1)⟩,⟨(R u84 Z967 84),(R (R Z5578 u60 60) u124 124),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1811,Z6534,Z1811,Z1811⟩,⟨(R u113 Z2708 113),Z7133,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z314,(R (R Z4837 u63 63) u127 127),(R Z7745 u40 40),Z314⟩,⟨Z1190,(R (R (R (R Z5861 u60 60) u63 63) u124 124) u127 127),Z1190,Z1190⟩,⟨Z2170,(R (R Z6749 u16 16) u80 80),Z2170,Z2170⟩,⟨(R Z2889 u88 88),(R (R (R Z7295 u16 16) u80 80) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z501,Z5091,Z7822,Z501⟩,⟨Z1380,Z6082,Z1380,Z1380⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z6858 u40 40),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3305,(R (R (R Z7415 u16 16) u40 40) u80 80),Z3305,Z3305⟩⟩,⟨⟨Z601,Z5308,Z601,Z601⟩,⟨(R u93 Z1498 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2478,(R Z6975 u88 88),Z2478,Z2478⟩,⟨Z3531,(R (R Z7484 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3843,(R Z7670 u88 88),(R u36 Z159 36)⟩,⟨(R u84 Z1029 84),(R (R Z5642 u63 63) u127 127),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R (R u36 Z1839 36) u40 40),Z6574,(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨Z2764,Z7162,Z2764,Z2764⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4901 u60 60) u124 124),Z7765,(R Z352 u103 103)⟩,⟨Z1216,Z5966,Z1216,Z1216⟩,⟨Z2188,(R (R Z6782 u16 16) u80 80),Z2188,Z2188⟩,⟨Z2965,(R Z7332 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z522,Z5141,Z522,Z522⟩,⟨Z1407,Z6144,Z1407,Z1407⟩,⟨(R u109 Z2322 109),Z6880,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3333,(R (R (R Z7433 u16 16) u80 80) u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5441,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1530 93),Z6360,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2523 49),Z7006,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3575,Z7548,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3679,(R Z7606 u40 40),(R u1 Z37 1)⟩,⟨Z767,Z5499,Z767,Z767⟩,⟨(R Z1604 u127 127),Z6432,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2574,(R (R Z7068 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z244,Z4744,Z7700,Z244⟩,⟨Z1107,(R (R Z5707 u63 63) u127 127),Z1107,Z1107⟩,⟨(R (R Z2081 u100 100) u103 103),Z6630,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R Z2836 u103 103),(R (R Z7201 u16 16) u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4978 u63 63) u127 127),Z7788,(R u1 Z408 1)⟩,⟨Z1322,Z6012,Z1322,Z1322⟩,⟨Z2231,(R Z6823 u88 88),Z2231,Z2231⟩,⟨(R (R Z3046 u124 124) u127 127),Z7364,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z557,Z5211,Z557,Z557⟩,⟨(R u84 Z1453 84),(R (R Z6234 u16 16) u80 80),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2361 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3432,(R (R Z7454 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3729,(R Z7638 u88 88),(R u65 Z69 65)⟩,⟨(R u84 Z924 84),Z5528,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6488 u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2613 113),(R Z7107 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z290,Z4809,(R Z7733 u40 40),Z290⟩,⟨(R Z1144 u88 88),(R (R Z5840 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2151,(R Z6719 u88 88),Z2151,Z2151⟩,⟨(R Z2866 u40 40),Z7258,(R Z2866 u40 40),(R Z2866 u40 40)⟩⟩,⟨⟨Z483,(R (R Z5048 u60 60) u124 124),(R Z7806 u40 40),Z483⟩,⟨Z1353,Z6058,Z1353,Z1353⟩,⟨(R u36 Z2253 36),Z6844,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3199,(R (R Z7401 u16 16) u80 80),Z3199,Z3199⟩⟩,⟨⟨Z580,Z5256,Z580,Z580⟩,⟨(R u93 Z1486 93),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2456 u40 40),Z6956,(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3489,(R (R Z7470 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3774,(R Z7658 u88 88),(R u65 Z117 65)⟩,⟨(R u84 Z971 84),(R (R (R (R Z5585 u60 60) u63 63) u124 124) u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6542,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u113 Z2726 113),Z7143,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z328,Z4855,Z7749,Z328⟩,⟨(R Z1196 u88 88),(R (R Z5865 u63 63) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2175,Z6757,Z2175,Z2175⟩,⟨Z2893,(R (R (R Z7299 u16 16) u40 40) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z505,Z5104,Z7827,Z505⟩,⟨Z1389,Z6092,Z1389,Z1389⟩,⟨(R u45 Z2298 45),(R Z6862 u40 40),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3312 u124 124) u127 127),(R (R Z7421 u16 16) u80 80),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z611,(R (R Z5312 u63 63) u127 127),Z611,Z611⟩,⟨(R u29 Z1502 29),(R (R Z6335 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2485 u80 80),(R Z6981 u88 88),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3542,(R Z7503 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3854,(R Z7674 u88 88),(R u84 Z175 84)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z5650 u60 60) u124 124),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u38 Z1943 38),Z6585,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2775,(R (R Z7173 u16 16) u80 80),Z2775,Z2775⟩⟩,⟨⟨Z359,Z4910,(R Z7771 u40 40),Z359⟩,⟨(R Z1224 u20 20),Z5976,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2199,(R (R Z6786 u16 16) u80 80),Z2199,Z2199⟩,⟨Z2979,(R Z7337 u88 88),Z2979,Z2979⟩⟩,⟨⟨Z534,(R (R Z5147 u63 63) u127 127),Z534,Z534⟩,⟨Z1411,Z6156,Z1411,Z1411⟩,⟨(R u109 Z2326 109),Z6892,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3351,(R (R Z7437 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z5451 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1534 93),Z6368,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2527 49),(R Z7011 u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3591,Z7563,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3686,(R Z7610 u40 40),(R u1 Z41 1)⟩,⟨(R Z774 u80 80),Z5504,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1628,(R Z6454 u88 88),Z1628,Z1628⟩,⟨(R u49 Z2578 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u38 Z262 38),Z4753,(R Z7706 u40 40),(R u38 Z262 38)⟩,⟨Z1116,(R (R Z5737 u63 63) u127 127),Z1116,Z1116⟩,⟨(R Z2107 u33 33),Z6644,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2840,(R Z7231 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z446 65),Z4997,Z7793,(R u65 Z446 65)⟩,⟨Z1328,Z6024,Z1328,Z1328⟩,⟨Z2237,(R Z6827 u88 88),Z2237,Z2237⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7372 u40 40),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z561,(R (R Z5221 u63 63) u127 127),Z561,Z561⟩,⟨(R u29 Z1469 29),Z6244,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2383 45),(R (R Z6939 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3452,(R (R Z7458 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3741,(R Z7645 u88 88),Z88⟩,⟨Z928,Z5538,Z928,Z928⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),Z6498,(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2617 113),(R Z7117 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z297 u102 102),Z4815,Z7737,(R Z297 u102 102)⟩,⟨Z1148,Z5848,Z1148,Z1148⟩,⟨Z2158,Z6724,Z2158,Z2158⟩,⟨Z2871,(R Z7266 u40 40),Z2871,Z2871⟩⟩,⟨⟨Z491,(R (R Z5054 u60 60) u124 124),(R Z7812 u40 40),Z491⟩,⟨Z1357,Z6066,Z1357,Z1357⟩,⟨(R Z2265 u60 60),Z6849,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3208,(R (R Z7406 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨(R Z588 u16 16),Z5266,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2460 u16 16) u40 40),Z6964,(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩,⟨Z3498,(R (R Z7474 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R (R Z7662 u40 40) u88 88),(R u65 Z127 65)⟩,⟨Z981,Z5601,Z981,Z981⟩,⟨(R u36 Z1822 36),Z6554,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u38 Z2742 38),(R Z7147 u40 40),(R u38 Z2742 38),(R u38 Z2742 38)⟩⟩,⟨⟨Z334,Z4887,Z7753,Z334⟩,⟨Z1200,(R (R (R (R Z5870 u60 60) u63 63) u124 124) u127 127),Z1200,Z1200⟩,⟨Z2179,Z6766,Z2179,Z2179⟩,⟨(R u113 Z2927 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z509,Z5116,Z7833,Z509⟩,⟨Z1393,(R (R Z6112 u16 16) u80 80),Z1393,Z1393⟩,⟨(R u109 Z2314 109),Z6866,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3317,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z615,Z5427,Z615,Z615⟩,⟨(R u29 Z1506 29),(R (R Z6344 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2506 113),(R Z6993 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3550,Z7521,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3866,(R Z7678 u88 88),(R u84 Z184 84)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z5660 u60 60) u124 124),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R (R u38 (R Z1948 u37 37) 38) u40 40),Z6592,(R (R u38 (R Z1948 u37 37) 38) u40 40),(R (R u38 (R Z1948 u37 37) 38) u40 40)⟩,⟨(R Z2783 u102 102),Z7187,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R Z376 u40 40),Z4932,(R Z7775 u40 40),(R Z376 u40 40)⟩,⟨(R u29 Z1266 29),(R Z5983 u88 88),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2211,(R (R Z6790 u16 16) u80 80),Z2211,Z2211⟩,⟨Z2991,(R Z7342 u88 88),Z2991,Z2991⟩⟩,⟨⟨Z542,Z5176,Z542,Z542⟩,⟨Z1416,Z6180,Z1416,Z1416⟩,⟨(R u45 (R u38 Z2331 38) 45),Z6900,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨Z3363,(R (R Z7442 u16 16) u80 80),Z3363,Z3363⟩⟩,⟨⟨Z715,Z5460,Z715,Z715⟩,⟨(R u29 Z1554 29),Z6384,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2531 49),Z7019,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3615,(R Z7576 u88 88),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40512 ok40512)
