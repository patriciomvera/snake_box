import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s28172 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3358987) (lf 57349) (lf 57349)) (node (lf 7969822186296669536392) (lf 139648446742556) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 499755) (lf 90169349013516) (lf 499755) (lf 499755)) (lf 17114603743)) (node (node (lf 79791760533807327459983364) (lf 3506497) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 819750800968704134) (lf 117659019165736) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1468229559387750471) (lf 13153992772) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 7986798631)) (node (node (lf 87420906365063) (lf 3408255) (lf 87420906365063) (lf 87420906365063)) (node (lf 1433647) (lf 116560447045686) (lf 1433647) (lf 1433647)) (lf 62128917192777) (lf 13503521126143666995246)) (node (node (lf 7822230218758660702340) (lf 94568200896536) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447589) (lf 747687708499165220) (lf 103916265447589) (lf 103916265447589)) (lf 9076770979996205891734) (lf 140204310421719))) (node (node (node (lf 4630585349) (lf 3277079) (lf 4630585349) (lf 4630585349)) (node (lf 846763051944411276) (lf 95668115193886) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 499741) (lf 140747018862606) (lf 499741) (lf 499741)) (lf 141302345490649)) (node (node (lf 110511187435657) (lf 3178833) (lf 110511187435657) (lf 110511187435657)) (node (lf 10920940896786378440740) (lf 9371846803936382615596) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57729259987013) (lf 15570108496) (lf 57729259987013) (lf 57729259987013)) (lf 13282160193960349040680)) (node (node (lf 44531361898509) (lf 7822122127965194256400) (lf 44531361898509) (lf 44531361898509)) (node (lf 16040452239) (lf 117661166649416) (lf 16040452239) (lf 16040452239)) (lf 1744981) (lf 1974385)) (node (node (lf 87421443301523) (lf 7896161310237346398232) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772698647) (lf 972886381565771846) (lf 31339772698647) (lf 31339772698647)) (lf 119311441764505) (lf 17248919773))) (node (node (node (lf 13221798021) (lf 3195173) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 7896161313535881281566) (lf 1351717) (lf 1351717)) (node (lf 4228309023) (lf 135249997512726) (lf 4228309023) (lf 4228309023)) (lf 1990891)) (node (node (lf 7453250302387237781643) (lf 3195235) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 128104447385737) (lf 109962840309806) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874249) (lf 140753461313646) (lf 57729796874249) (lf 57729796874249)) (lf 1080992018976014504)) (node (node (lf 12013723795) (lf 95667175669776) (lf 12013723795) (lf 12013723795)) (node (lf 131953073684624) (lf 131955623329876) (lf 131953073684624) (lf 131953073684624)) (lf 134704738771141) (lf 141303419347177)) (node (node (lf 6715326495144419672198) (lf 92369446043676) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968418983) (lf 118756383326216) (lf 135801968418983) (lf 135801968418983)) (lf 778267) (lf 1153061708850118846))) (node (node (node (lf 11208302727) (lf 3195187) (lf 11208302727) (lf 11208302727)) (node (lf 1026915284316102788) (lf 9371729708147047514152) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 175930450886712) (lf 11140726822) (lf 175930450886712) (lf 175930450886712)) (lf 15638241477)) (node (node (lf 702640716170477700) (lf 3285391) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 59926403915789) (lf 7822320306140008218676) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044953874296258696) (lf 882806687403638840) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16175177963)) (node (node (lf 99516339626131) (lf 139647641436176) (lf 99516339626131) (lf 99516339626131)) (node (lf 29140480991253) (lf 10403102742) (lf 29140480991253) (lf 29140480991253)) (lf 65426915254295) (lf 1675403390463279188)) (node (node (lf 48932092846089) (lf 98966515908636) (lf 48932092846089) (lf 48932092846089)) (node (lf 3825639465) (lf 8560117987306438590472) (lf 3825639465) (lf 3825639465)) (lf 6241820701) (lf 3195139)))) (node (node (node (node (lf 1161938600137375748) (lf 3293453) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 253979) (lf 9371900838335818137628) (lf 253979) (lf 253979)) (node (lf 1548467) (lf 9395896332) (lf 1548467) (lf 1548467)) (lf 14967038111)) (node (node (lf 79791760605869320014209028) (lf 3195205) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1035927981531652230) (lf 7822203208151649861676) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1468229559387742214) (lf 130855037943876) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 15638257863)) (node (node (lf 10671497359) (lf 3539327) (lf 10671497359) (lf 10671497359)) (node (lf 61026049777679) (lf 7896161326730020814902) (lf 61026049777679) (lf 61026049777679)) (lf 1513271053890756680) (lf 140203907735783)) (node (node (lf 30238247673875) (lf 98966247473176) (lf 30238247673875) (lf 30238247673875)) (node (lf 134702591025301) (lf 972867689868099620) (lf 134702591025301) (lf 134702591025301)) (lf 53332287348821) (lf 140204310323383))) (node (node (node (lf 2483200005) (lf 3490073) (lf 2483200005) (lf 2483200005)) (node (lf 8117414155484147122316) (lf 98966650126366) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058221) (lf 101165002326036) (lf 12685058221) (lf 12685058221)) (lf 140752589668572)) (node (node (lf 7379454313395251101828) (lf 3359063) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 7896161321232462676012) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120453641) (lf 16509747280) (lf 44535120453641) (lf 44535120453641)) (lf 13282160193960214593576)) (node (node (lf 1225023080250851340) (lf 86871082516496) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 11745468561) (lf 117661971955796) (lf 11745468561) (lf 11745468561)) (lf 64327135043605) (lf 70926084202577)) (node (node (lf 100615985504407) (lf 139648178307096) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424633258007) (lf 76974940848136) (lf 65424633258007) (lf 65424633258007)) (lf 123709622493385) (lf 140753864720572))) (node (node (node (lf 1543577607) (lf 3326245) (lf 1543577607) (lf 1543577607)) (node (lf 10773348923201055662084) (lf 9371909846634584522782) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 8523341855) (lf 101166076067876) (lf 8523341855) (lf 8523341855)) (lf 7852597349)) (node (node (lf 24740957921293) (lf 3539301) (lf 24740957921293) (lf 24740957921293)) (node (lf 128105521160329) (lf 1425454) (lf 128105521160329) (lf 128105521160329)) (node (lf 110514274869385) (lf 6789149506826970382372) (lf 110514274869385) (lf 110514274869385)) (lf 15906726091)) (node (node (lf 29138736029715) (lf 98965710602256) (lf 29138736029715) (lf 29138736029715)) (node (lf 3691421747) (lf 131956428636256) (lf 3691421747) (lf 3691421747)) (lf 121510330671253) (lf 1153054011731837160)) (node (node (lf 7896026205551489900678) (lf 94568469331996) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135801968320663) (lf 6125057697579801018376) (lf 135801968320663) (lf 135801968320663)) (lf 1810635) (lf 2105473))) (node (node (node (lf 13355835527) (lf 3424567) (lf 13355835527) (lf 13355835527)) (node (lf 30239724216359) (lf 100066832859176) (lf 30239724216359) (lf 30239724216359)) (node (lf 1459221259681832964) (lf 135251071254566) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 15906676901)) (node (node (lf 774704907479523460) (lf 3178869) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11611234469) (lf 117659824472116) (lf 11611234469) (lf 11611234469)) (node (lf 1663115) (lf 1071964470836330564) (lf 1663115) (lf 1663115)) (lf 132507057823917)) (node (node (lf 99516339658901) (lf 123154966773776) (lf 99516339658901) (lf 99516339658901)) (node (lf 64325255864357) (lf 13154607172) (lf 64325255864357) (lf 64325255864357)) (lf 103367511432038939215151126) (lf 16443662517)) (node (node (lf 84122774184073) (lf 7822239228152575868956) (lf 84122774184073) (lf 84122774184073)) (node (lf 11511025036863824265240) (lf 891787498379329544) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1810645) (lf 3293443)))) (node (node (node (node (lf 1138823) (lf 3457297) (lf 1138823) (lf 1138823)) (node (lf 1302683) (lf 139648446742556) (lf 1302683) (lf 1302683)) (node (lf 1564843) (lf 135249326424076) (lf 1564843) (lf 1564843)) (lf 1843297)) (node (node (lf 110512261111943) (lf 3162439) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727112241189) (lf 100067101294636) (lf 57727112241189) (lf 57727112241189)) (node (lf 118210990497927) (lf 13288210502) (lf 118210990497927) (lf 118210990497927)) (lf 16040911015)) (node (node (lf 11745222795) (lf 7379382255796850196496) (lf 11745222795) (lf 11745222795)) (node (lf 11745452199) (lf 139650191573046) (lf 11745452199) (lf 11745452199)) (lf 5839167571) (lf 17114718443)) (node (node (lf 47830433718279) (lf 100065759117336) (lf 47830433718279) (lf 47830433718279)) (node (lf 6936804533563976614036) (lf 891803996086911014) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 48934106505241) (lf 1144050111280365750))) (node (node (node (lf 10000343173) (lf 3473693) (lf 10000343173) (lf 10000343173)) (node (lf 10551960982613777399822) (lf 109961766567966) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548461) (lf 118757188632596) (lf 1548461) (lf 1548461)) (lf 876645)) (node (node (lf 1138699) (lf 3391835) (lf 1138699) (lf 1138699)) (node (lf 101716168335497) (lf 131952938975276) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933703852101) (lf 130856380121176) (lf 48933703852101) (lf 48933703852101)) (lf 132506789388457)) (node (node (lf 9731956873) (lf 6715371526736136437776) (lf 9731956873) (lf 9731956873)) (node (lf 16174669969) (lf 1753174) (lf 16174669969) (lf 16174669969)) (lf 119311307530437) (lf 13577380161132323242064)) (node (node (lf 118209782161559) (lf 7822131141761518780444) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957927) (lf 6124994647185017716744) (lf 101717107957927) (lf 101717107957927)) (lf 1008925627905638600) (lf 115457138711704186634747966))) (node (node (node (lf 2617368583) (lf 3260711) (lf 2617368583) (lf 2617368583)) (node (lf 125905692598437) (lf 94569274638376) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819226783) (lf 118758262374436) (lf 12819226783) (lf 12819226783)) (lf 7315693637)) (node (node (lf 86321394720907) (lf 3309929) (lf 86321394720907) (lf 86321394720907)) (node (lf 11745468587) (lf 117659421818926) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906181) (lf 8560118002699601379364) (lf 128107668906181) (lf 128107668906181)) (lf 1941613)) (node (node (lf 46731190542357) (lf 7822239221555506102288) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282405043) (lf 747682759421771784) (lf 12282405043) (lf 12282405043)) (lf 9003002018649834406036) (lf 7986896947)) (node (node (lf 31337759301653) (lf 7895990175650529263644) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076626847213796245654) (lf 9445471630853560107016) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1826971) (lf 8657969249))) (node (node (node (lf 7305658333200028598407) (lf 3391803) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10847144907794660253702) (lf 8855337967672552390696) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 117111478853765) (lf 12348686392) (lf 117111478853765) (lf 117111478853765)) (lf 1892455)) (node (node (lf 25840603750407) (lf 3277175) (lf 25840603750407) (lf 25840603750407)) (node (lf 12684992677) (lf 116560312827956) (lf 12684992677) (lf 12684992677)) (node (lf 14966907023) (lf 1044943972181082182) (lf 14966907023) (lf 14966907023)) (lf 1957999)) (node (node (lf 117110136316053) (lf 7379400274593406222360) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025198314593337380) (lf 15570526312) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 122610110881943) (lf 1103514964915290292)) (node (node (lf 119309428007063) (lf 7822320292945868685340) (lf 119309428007063) (lf 119309428007063)) (node (lf 101716973658265) (lf 972852292208951304) (lf 101716973658265) (lf 101716973658265)) (lf 6510338135) (lf 3514795)))) (node (node (node (node (lf 1089541) (lf 3178773) (lf 1089541) (lf 1089541)) (node (lf 10478164998020038606868) (lf 92369580261406) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1400987) (lf 9530114062) (lf 1400987) (lf 1400987)) (lf 12987084341976450695256)) (node (node (lf 92919001325701) (lf 3293511) (lf 92919001325701) (lf 92919001325701)) (node (lf 31338833158153) (lf 9371765739143089799212) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035945575462789254) (lf 134153707094086) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 9076870068535266164902)) (node (node (lf 11745353871) (lf 6198808649475800924176) (lf 11745353871) (lf 11745353871)) (node (lf 11745419407) (lf 1638472) (lf 11745419407) (lf 11745419407)) (lf 14295916691) (lf 140203773452463)) (node (node (lf 84022336846697872777953286) (lf 117657945423896) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857884217955877012) (lf 1044936279022436408) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 53332287234073) (lf 9372058511608756486326))) (node (node (node (lf 11074117765) (lf 3440927) (lf 11074117765) (lf 11074117765)) (node (lf 999886538786652302) (lf 117658348077086) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 516143) (lf 101165136543766) (lf 516143) (lf 516143)) (lf 1925349)) (node (node (lf 11476770955) (lf 3490145) (lf 11476770955) (lf 11476770955)) (node (lf 11342749833) (lf 100067235512366) (lf 11342749833) (lf 11342749833)) (node (lf 48933166948361) (lf 140753058660456) (lf 48933166948361) (lf 48933166948361)) (lf 1080992019110461608)) (node (node (lf 82814444134824463330082835) (lf 9371702673355143708688) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16174620817) (lf 139654083887216) (lf 16174620817) (lf 16174620817)) (lf 117112149942421) (lf 16175194349)) (node (node (lf 100615985488007) (lf 7379454319987958022172) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107859607) (lf 101164197019656) (lf 101717107859607) (lf 101717107859607)) (lf 778333) (lf 141304358953199))) (node (node (node (lf 4765048839) (lf 3391789) (lf 4765048839) (lf 4765048839)) (node (lf 125905692565637) (lf 6715398561528040243240) (lf 125905692565637) (lf 125905692565637)) (node (lf 175926021685304) (lf 135250937036836) (lf 175926021685304) (lf 175926021685304)) (lf 6778560549)) (node (node (lf 95117487743109) (lf 3244397) (lf 95117487743109) (lf 95117487743109)) (node (lf 15772016811) (lf 139649654702126) (lf 15772016811) (lf 15772016811)) (node (lf 1044953874296258756) (lf 9445561719338782097446) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 13429734148749317144620)) (node (node (lf 83418980840614172431630340) (lf 109960827043856) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16308953267) (lf 10403086356) (lf 16308953267) (lf 16308953267)) (lf 1761367) (lf 16577880243)) (node (node (lf 48932092846103) (lf 7379508363183486566428) (lf 48932092846103) (lf 48932092846103)) (node (lf 3825655861) (lf 7969741112153366380552) (lf 3825655861) (lf 3825655861)) (lf 999920077649821850) (lf 17248952545))) (node (node (node (lf 40133852209159) (lf 3375425) (lf 40133852209159) (lf 40133852209159)) (node (lf 127005875314855) (lf 1376296) (lf 127005875314855) (lf 127005875314855)) (node (lf 125357748953220) (lf 130854232637496) (lf 125357748953220) (lf 125357748953220)) (lf 7047274535)) (node (node (lf 9961448981879765196806) (lf 3219847) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 15906218125) (lf 109963377180726) (lf 15906218125) (lf 15906218125)) (node (lf 130855441318030) (lf 8560262136579375169606) (lf 130855441318030) (lf 130855441318030)) (lf 69826572574767)) (node (node (lf 117110136283269) (lf 6641584554839210524696) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973740181) (lf 16509747227) (lf 101716973740181) (lf 101716973740181)) (lf 135804116066455) (lf 13798732086116386390070)) (node (node (lf 119309428007049) (lf 116558702215196) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717040758936) (lf 1107960283043332104) (lf 101717040758936) (lf 101717040758936)) (lf 6376054815) (lf 3211529))))) (node (node (node (node (node (lf 90119) (lf 3178765) (lf 90119) (lf 90119)) (node (lf 972878684850667656) (lf 7896161312436369653788) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 417835) (lf 91268860657676) (lf 417835) (lf 417835)) (lf 15101321375)) (node (node (lf 79791760605864921497911300) (lf 3522881) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035927981531660455) (lf 131952670539816) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1468220762355195910) (lf 118760409858116) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 6912794663)) (node (node (lf 96216999387271) (lf 3441023) (lf 96216999387271) (lf 96216999387271)) (node (lf 25841409253391) (lf 117659958689846) (lf 25841409253391) (lf 25841409253391)) (lf 53331750363153) (lf 13503584176538450182190)) (node (node (lf 7822230220957683957892) (lf 95667712540696) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916265447573) (lf 828752501791981604) (lf 103916265447573) (lf 103916265447573)) (lf 9076798002144061472918) (lf 140204310421687))) (node (node (node (lf 1409392645) (lf 3326231) (lf 1409392645) (lf 1409392645)) (node (lf 990878240020267148) (lf 8855220868584682405918) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094074925) (lf 82473304375316) (lf 4094074925) (lf 4094074925)) (lf 141302345474265)) (node (node (lf 110512261243017) (lf 3211601) (lf 110512261243017) (lf 110512261243017)) (node (lf 11342766245) (lf 116559775957036) (lf 11342766245) (lf 11342766245)) (node (lf 40136939708425) (lf 15838576720) (lf 40136939708425) (lf 40136939708425)) (lf 108807456308923179341512744)) (node (node (lf 44531361898505) (lf 85771570872336) (lf 44531361898505) (lf 44531361898505)) (node (lf 131403384938639) (lf 123158724870216) (lf 131403384938639) (lf 131403384938639)) (lf 64327403610181) (lf 62129856946281)) (node (node (lf 100615582834835) (lf 116558433779736) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424767508519) (lf 1044943975603830854) (lf 65424767508519) (lf 65424767508519)) (lf 123709622509769) (lf 17248919741))) (node (node (node (lf 7231862348606289805445) (lf 3227941) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29140078370853) (lf 8855392005370522796062) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341879) (lf 140747555733526) (lf 8523341879) (lf 8523341879)) (lf 133056612319460)) (node (node (lf 1155085) (lf 3228003) (lf 1155085) (lf 1155085)) (node (lf 12416524425) (lf 109962840309806) (lf 12416524425) (lf 12416524425)) (node (lf 57730333745161) (lf 135256305746036) (lf 57730333745161) (lf 57730333745161)) (lf 1925227)) (node (node (lf 14161207443) (lf 7822203192758487072784) (lf 14161207443) (lf 14161207443)) (node (lf 131953073651856) (lf 139652204838996) (lf 131953073651856) (lf 131953073651856)) (lf 119311307415701) (lf 16175177961)) (node (node (lf 7895918115861830975622) (lf 9371702679952213475356) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968418967) (lf 127552476479496) (lf 135801968418967) (lf 135801968418967)) (lf 104576584825608356753915930) (lf 1153061708849987774))) (node (node (node (lf 13355786375) (lf 3391797) (lf 13355786375) (lf 13355786375)) (node (lf 1026919682362613892) (lf 7822230227550390878248) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 175930450870328) (lf 118758396592166) (lf 175930450870328) (lf 175930450870328)) (lf 15638241445)) (node (node (lf 774698310208405636) (lf 3375473) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11068316684945203691532) (lf 7896107282434980642868) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1044953874296242312) (lf 891813886658396216) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 132507057873069)) (node (node (lf 117108525670547) (lf 116557896908816) (lf 117108525670547) (lf 117108525670547)) (node (lf 64324987412517) (lf 11007123492) (lf 64324987412517) (lf 64324987412517)) (lf 65427317907479) (lf 1675403390463279156)) (node (node (lf 10330573028832560988180) (lf 9371756723147742019612) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825639449) (lf 9445561702846107680776) (lf 3825639449) (lf 3825639449)) (lf 15101305045) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 3162383) (lf 1106053) (lf 1106053)) (node (lf 221203) (lf 117658213859356) (lf 221203) (lf 221203)) (node (lf 1548459) (lf 118756651761676) (lf 1548459) (lf 1548459)) (lf 2089183)) (node (node (lf 84122371432583) (lf 3227973) (lf 84122371432583) (lf 84122371432583)) (node (lf 1384489) (lf 95669054717996) (lf 1384489) (lf 1384489)) (node (lf 14430052551) (lf 134153572876356) (lf 14430052551) (lf 14430052551)) (lf 15638257831)) (node (node (lf 11745239183) (lf 5756068777307456864272) (lf 11745239183) (lf 11745239183)) (node (lf 11142112669538808283150) (lf 116560447045686) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 1513262256791027728) (lf 16175194343)) (node (node (lf 47830433718291) (lf 98966247473176) (lf 47830433718291) (lf 47830433718291)) (node (lf 103915996881045) (lf 1044925283906158628) (lf 103915996881045) (lf 103915996881045)) (lf 48934106603545) (lf 140204310192311))) (node (node (node (lf 4630683653) (lf 3375389) (lf 4630683653) (lf 4630683653)) (node (lf 1302559) (lf 100066161770526) (lf 1302559) (lf 1302559)) (node (lf 12685058205) (lf 107762072190996) (lf 12685058205) (lf 12685058205)) (lf 140752589668568)) (node (node (lf 7379454317793297612932) (lf 3424599) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12416524455) (lf 116559775957036) (lf 12416524455) (lf 12416524455)) (node (lf 57730333745223) (lf 17180917840) (lf 57730333745223) (lf 57730333745223)) (lf 132506789404873)) (node (node (lf 1225023080250851336) (lf 86871082516496) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 16174669997) (lf 131955623329876) (lf 16174669997) (lf 16174669997)) (lf 102762974726248130400632852) (lf 62129722695761)) (node (node (lf 118208171548823) (lf 6346391615862070296604) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424633159703) (lf 78074452492296) (lf 65424633159703) (lf 65424633159703)) (lf 123709622493337) (lf 140753327849660))) (node (node (node (lf 2617319431) (lf 3162407) (lf 2617319431) (lf 2617319431)) (node (lf 10773348927599102173188) (lf 131951999451166) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12819292335) (lf 107763145932836) (lf 12819292335) (lf 12819292335)) (lf 7047258181)) (node (node (lf 24740957888517) (lf 3178857) (lf 24740957888517) (lf 24740957888517)) (node (lf 8560118005452542083208) (lf 7896161322331974303790) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906183) (lf 7969741127546529169444) (lf 128107668906183) (lf 128107668906183)) (lf 15906726059)) (node (node (lf 29139004465171) (lf 7822230214356251344912) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187603) (lf 139654083887216) (lf 3557187603) (lf 3557187603)) (lf 134704470204565) (lf 1990771)) (node (node (lf 7896026205551422750854) (lf 94568469331996) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7010591510958326464662) (lf 6789140484234552836104) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1810587) (lf 70927023743073))) (node (node (node (lf 11208417415) (lf 3178809) (lf 11208417415) (lf 11208417415)) (node (lf 25841275035655) (lf 109962437656616) (lf 25841275035655) (lf 25841275035655)) (node (lf 11953940565910847266820) (lf 140748629475366) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 16443547845)) (node (node (lf 1171471) (lf 3277173) (lf 1171471) (lf 1171471)) (node (lf 11611234445) (lf 131953475846196) (lf 11611234445) (lf 11611234445)) (node (lf 16040681671) (lf 1098986069003206724) (lf 16040681671) (lf 16040681671)) (lf 16175177901)) (node (node (lf 117108525703317) (lf 131951059927056) (lf 117108525703317) (lf 117108525703317)) (node (lf 64325255864341) (lf 13288824902) (lf 64325255864341) (lf 64325255864341)) (lf 119311441748167) (lf 16443547861)) (node (node (lf 119307280507029) (lf 100066027552796) (lf 119307280507029) (lf 119307280507029)) (node (lf 101717107974313) (lf 7969885227341442498568) (lf 101717107974313) (lf 101717107974313)) (lf 14832803997) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3490065) (lf 1204359) (lf 1204359)) (node (lf 1269907) (lf 6346436652957855711262) (lf 1269907) (lf 1269907)) (node (lf 1564827) (lf 140746884644876) (lf 1564827) (lf 1564827)) (lf 53332690018385)) (node (node (lf 84122371432581) (lf 3211591) (lf 84122371432581) (lf 84122371432581)) (node (lf 31338833174537) (lf 7822239236948668891180) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503909063) (lf 118760544075846) (lf 15503909063) (lf 15503909063)) (lf 16577781959)) (node (node (lf 96217938911367) (lf 7822104113566684741648) (lf 96217938911367) (lf 96217938911367)) (node (lf 11745452175) (lf 116561655005256) (lf 11745452175) (lf 11745452175)) (lf 5839151123) (lf 140203773485231)) (node (node (lf 47832447000599) (lf 109961363914776) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759972) (lf 972868789379727398) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 53332287332425) (lf 1144050111280234678))) (node (node (node (lf 11074084997) (lf 3490077) (lf 11074084997) (lf 11074084997)) (node (lf 105014031999119) (lf 7822320294045380313118) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548445) (lf 127553281785876) (lf 1548445) (lf 1548445)) (lf 942183)) (node (node (lf 1006739467) (lf 3318163) (lf 1006739467) (lf 1006739467)) (node (lf 128105521160359) (lf 139649520484396) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874309) (lf 135254426697816) (lf 57729796874309) (lf 57729796874309)) (lf 128108474212521)) (node (node (lf 9731940489) (lf 7379454313390888255504) (lf 9731940489) (lf 9731940489)) (node (lf 11611218065) (lf 139652339056726) (lf 11611218065) (lf 11611218065)) (lf 134704738771155) (lf 13577380161132188991568)) (node (node (lf 100615985488019) (lf 86871887822876) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091751) (lf 7305586267904576503816) (lf 105015777091751) (lf 105015777091751)) (lf 1008925627905638552) (lf 115457138711704186634616894))) (node (node (node (lf 4764852231) (lf 3309863) (lf 4764852231) (lf 4764852231)) (node (lf 99517145063557) (lf 7895981175048344272936) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325167) (lf 127554355527716) (lf 17114325167) (lf 17114325167)) (lf 7315693605)) (node (node (lf 95117487743115) (lf 3342697) (lf 95117487743115) (lf 95117487743115)) (node (lf 11611234443) (lf 9371909855430677545006) (lf 11611234443) (lf 11611234443)) (node (lf 119310502109321) (lf 9445561718239270469668) (lf 119310502109321) (lf 119310502109321)) (lf 62129722712109)) (node (node (lf 46732801155093) (lf 100065222246416) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170899) (lf 828747552714588168) (lf 12148170899) (lf 12148170899)) (lf 9002984002601856041108) (lf 16577896691)) (node (node (lf 48929945346069) (lf 95667980976156) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651826838) (lf 6789149491433807593480) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1728715) (lf 17249067249))) (node (node (node (lf 1122313) (lf 3473723) (lf 1122313) (lf 1122313)) (node (lf 10847144912192706764806) (lf 109962437656616) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 125907571875973) (lf 118759604551736) (lf 125907571875973) (lf 125907571875973)) (lf 7449944167)) (node (node (lf 9961376916589078724614) (lf 3342711) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11611185293) (lf 117659824472116) (lf 11611185293) (lf 11611185293)) (node (lf 16040648847) (lf 1071965570347958342) (lf 16040648847) (lf 16040648847)) (lf 69826572574827)) (node (node (lf 99516339626117) (lf 85772107743256) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568025198314593337364) (lf 15838961772) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 135804250415303) (lf 2023543)) (node (node (lf 101715094446217) (lf 8855337961075482624028) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717040857256) (lf 1044909887320621064) (lf 101717040857256) (lf 101717040857256)) (lf 8523620447) (lf 3547567)))) (node (node (node (node (lf 872488965) (lf 3277077) (lf 872488965) (lf 872488965)) (node (lf 10478164998020038606860) (lf 9371702681051725103134) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 855787295240175770) (lf 118756785979406) (lf 855787295240175770) (lf 855787295240175770)) (lf 12987084341976450695248)) (node (node (lf 110511187370117) (lf 3342663) (lf 110511187370117) (lf 110511187370117)) (node (lf 57728185999397) (lf 109962706092076) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 135253218738246) (lf 1646665) (lf 1646665)) (lf 1908841)) (node (node (lf 6420178585566483398790) (lf 6641530507245635469328) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16040452263) (lf 139651399532616) (lf 16040452263) (lf 16040452263)) (lf 16309215443) (lf 16040911023)) (node (node (lf 84023517546408279848181778) (lf 131951596797976) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 9002857885867424645268) (lf 891820488761327684) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 12691760790363645214744) (lf 1040507))) (node (node (node (lf 13221601413) (lf 3473695) (lf 13221601413) (lf 13221601413)) (node (lf 999903581552459926) (lf 131951999451166) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 516127) (lf 108861718052886) (lf 516127) (lf 516127)) (lf 1990885)) (node (node (lf 13624254603) (lf 3514795) (lf 13624254603) (lf 13624254603)) (node (lf 15637749925) (lf 7896026214343152943150) (lf 15637749925) (lf 15637749925)) (node (lf 57729259970569) (lf 135255768875116) (lf 57729259970569) (lf 57729259970569)) (lf 8855486620552901755048)) (node (node (lf 10134659219) (lf 94567664025616) (lf 10134659219) (lf 10134659219)) (node (lf 95669055717520) (lf 2080894) (lf 95669055717520) (lf 95669055717520)) (lf 121510599237829) (lf 141303419363561)) (node (node (lf 118208171532423) (lf 92369446043676) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669479) (lf 107761266884616) (lf 135802102669479) (lf 135802102669479)) (lf 761939) (lf 141304358953151))) (node (node (node (lf 79187223900077411688054791) (lf 3457325) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 125906229436549) (lf 7379481348182792060968) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441222253663977528) (lf 140748495257636) (lf 1441222253663977528) (lf 1441222253663977528)) (lf 107598678076773038304034852)) (node (node (lf 95118293082253) (lf 3309933) (lf 95118293082253) (lf 95118293082253)) (node (lf 15771984011) (lf 8855256909476329340980) (lf 15771984011) (lf 15771984011)) (node (lf 972888033719779464) (lf 882796791798988838) (lf 972888033719779464) (lf 972888033719779464)) (lf 1639371844329750572)) (node (node (lf 86321931657363) (lf 116557896908816) (lf 86321931657363) (lf 86321931657363)) (node (lf 1089971177462849682) (lf 738675560972320788) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 65426915254355) (lf 16309182643)) (node (node (lf 31337759285257) (lf 98966515908636) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772813337) (lf 8560036922513145774088) (lf 31339772813337) (lf 31339772813337)) (lf 1810525) (lf 141304291786976))) (node (node (node (lf 40133852274697) (lf 3408193) (lf 40133852274697) (lf 40133852274697)) (node (lf 100617059360903) (lf 7896161319033439420456) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026937276696404100) (lf 135252279214136) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7449927751)) (node (node (lf 87420906365067) (lf 3416479) (lf 87420906365067) (lf 87420906365067)) (node (lf 103915460010125) (lf 7822320307239519846454) (lf 103915460010125) (lf 103915460010125)) (node (lf 130856783528078) (lf 1044953867785797712) (lf 130856783528078) (lf 130856783528078)) (lf 69826438324271)) (node (node (lf 6641530511650192507012) (lf 7379454317788934766616) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702591025331) (lf 16510050422) (lf 134702591025331) (lf 134702591025331)) (lf 9076798002144061571270) (lf 13798732086116386258998)) (node (node (lf 828746454143238280) (lf 117658213859356) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101716906541208) (lf 8560262102494514708488) (lf 101716906541208) (lf 101716906541208)) (lf 8523603999) (lf 3227913))))) (node (node (node (node (node (lf 155655) (lf 3195149) (lf 155655) (lf 155655)) (node (lf 972878684850651272) (lf 8855392004271011168284) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 94905178124558540946620442) (lf 101164465455116) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1827031)) (node (node (lf 79791760605869319544422404) (lf 3547567) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1035923583082487942) (lf 139649252048936) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1468229558448218118) (lf 127556503011396) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 16040927463)) (node (node (lf 9731956871) (lf 3473791) (lf 9731956871) (lf 9731956871)) (node (lf 61026049810471) (lf 1490998) (lf 61026049810471) (lf 61026049810471)) (lf 62127843385361) (lf 140203907735787)) (node (node (lf 7822230220957885309060) (lf 9371729699350954491928) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973625493) (lf 882795697320525860) (lf 101716973625493) (lf 101716973625493)) (lf 9076798001593970114710) (lf 135805995245751))) (node (node (node (lf 2483134469) (lf 3408153) (lf 2483134469) (lf 2483134469)) (node (lf 990895282651873428) (lf 95668115193886) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094074909) (lf 90169885884436) (lf 4094074909) (lf 4094074909)) (lf 123709958095064)) (node (node (lf 6198790635083801870468) (lf 3244369) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335525) (lf 1409068) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933703852103) (lf 15972810832) (lf 48933703852103) (lf 48933703852103)) (lf 13282128667113555558440)) (node (node (lf 44531361882121) (lf 6198817656675055681552) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781505959233624260750) (lf 131954818023496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 48933972254741) (lf 62129856946257)) (node (node (lf 118207768879251) (lf 117657945423896) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424767508503) (lf 1044953871208480856) (lf 65424767508503) (lf 65424767508503)) (lf 123709622509721) (lf 140753864851676))) (node (node (node (lf 1105927) (lf 3260709) (lf 1105927) (lf 1105927)) (node (lf 55528894341157) (lf 116558836432926) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228243487) (lf 7305658333195195957270) (lf 4228243487) (lf 4228243487)) (lf 1876069)) (node (node (lf 15944059559947) (lf 3309923) (lf 15944059559947) (lf 15944059559947)) (node (lf 15637881001) (lf 116559910174766) (lf 15637881001) (lf 15637881001)) (node (lf 119310502125765) (lf 140753863966836) (lf 119310502125765) (lf 119310502125765)) (lf 7449976939)) (node (node (lf 7748434236364146507923) (lf 95667175669776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131952939434128) (lf 131955757547606) (lf 131952939434128) (lf 131952939434128)) (lf 134704738771093) (lf 17248952557)) (node (node (lf 7896026205551489900690) (lf 6641602571436743295004) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 105015642742935) (lf 135249057988616) (lf 105015642742935) (lf 105015642742935)) (lf 1827037) (lf 1153061708313116862))) (node (node (node (lf 10134610055) (lf 3359031) (lf 10134610055) (lf 10134610055)) (node (lf 1026919682631049348) (lf 98967321215016) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1459221260487163973) (lf 127554489745446) (lf 1459221260487163973) (lf 1459221260487163973)) (lf 16443613413)) (node (node (lf 774704907479523466) (lf 3457393) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11068532865973856059428) (lf 109963242962996) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 181426532737034) (lf 1044936275599687736) (lf 181426532737034) (lf 181426532737034)) (lf 15906726061)) (node (node (lf 117110136283283) (lf 9371900831738748370960) (lf 117110136283283) (lf 117110136283283)) (node (lf 64324987412501) (lf 11141341222) (lf 64324987412501) (lf 64324987412501)) (lf 65426780905495) (lf 13724904574675183108148)) (node (node (lf 10330573028832560988168) (lf 7379517370382741323804) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339638497305) (lf 882780299124572168) (lf 31339638497305) (lf 31339638497305)) (lf 1843421) (lf 3227907)))) (node (node (node (node (lf 1138821) (lf 3244303) (lf 1138821) (lf 1138821)) (node (lf 221195) (lf 9371909845535072895004) (lf 221195) (lf 221195)) (node (lf 1548443) (lf 127552744914956) (lf 1548443) (lf 1548443)) (lf 1826975)) (node (node (lf 92918464454791) (lf 3293509) (lf 92918464454791) (lf 92918464454791)) (node (lf 31338833174565) (lf 98967589650476) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503794375) (lf 135253084520516) (lf 15503794375) (lf 15503794375)) (lf 16577847527)) (node (node (lf 96217938911371) (lf 6420151563962208682000) (lf 96217938911371) (lf 96217938911371)) (node (lf 11142328850567594852390) (lf 123157516910646) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1513271052884049936) (lf 17114734831)) (node (node (lf 30238650343447) (lf 7379517368183718068248) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702859460757) (lf 828753601303609382) (lf 134702859460757) (lf 134702859460757)) (lf 53332287348809) (lf 135805189939383))) (node (node (node (lf 4630814725) (lf 3391773) (lf 4630814725) (lf 4630814725)) (node (lf 10551816850382935736334) (lf 100066161770526) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548469) (lf 108861583835156) (lf 1548469) (lf 1548469)) (lf 140752589652184)) (node (node (lf 7379454317793767399558) (lf 3490135) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11342766217) (lf 9371900847131911159852) (lf 11342766217) (lf 11342766217)) (node (lf 48933166964745) (lf 127557845188696) (lf 48933166964745) (lf 48933166964745)) (lf 128108608430249)) (node (node (lf 79724190736521) (lf 9371657637358869921808) (lf 79724190736521) (lf 79724190736521)) (node (lf 11745435793) (lf 1736788) (lf 11745435793) (lf 11745435793)) (lf 102762974708232082422267924) (lf 70926084186193)) (node (node (lf 100615582834823) (lf 6641539521041959993372) (lf 100615582834823) (lf 100615582834823)) (node (lf 93694038668630720082395158) (lf 81372987424776) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 119311307448473) (lf 134156258083004))) (node (node (node (lf 4764803079) (lf 3211559) (lf 4764803079) (lf 4764803079)) (node (lf 10773348927599370608644) (lf 139648580960286) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12819292319) (lf 108862657576996) (lf 12819292319) (lf 12819292319)) (lf 7047258149)) (node (node (lf 9887580933094851559428) (lf 3211625) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1400875) (lf 116559910174766) (lf 1400875) (lf 1400875)) (node (lf 119310502125705) (lf 8560036937906308562980) (lf 119310502125705) (lf 119310502125705)) (lf 16040943819)) (node (node (lf 46731190509587) (lf 98965710602256) (lf 46731190509587) (lf 46731190509587)) (node (lf 7717953587) (lf 10402988040) (lf 7717953587) (lf 7717953587)) (lf 9003002018649834406084) (lf 7986913395)) (node (node (lf 1253401) (lf 9371720694350722990108) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 7969732104954111623176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1827027) (lf 8658083953))) (node (node (node (lf 13355901063) (lf 3211577) (lf 13355901063) (lf 13355901063)) (node (lf 10846928735012546469894) (lf 7822320299542938452008) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1459221260487139332) (lf 107764488110136) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 16443547813)) (node (node (lf 25840603766799) (lf 3162487) (lf 25840603766799) (lf 25840603766799)) (node (lf 15906218155) (lf 1474612) (lf 15906218155) (lf 15906218155)) (node (lf 13624729743) (lf 1107993268392165444) (lf 13624729743) (lf 13624729743)) (lf 15906676909)) (node (node (lf 99516071190661) (lf 139647641436176) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325524299813) (lf 1269840) (lf 64325524299813) (lf 64325524299813)) (lf 119311441748119) (lf 16443547829)) (node (node (lf 101715094462601) (lf 9371765730346996776988) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107974297) (lf 8560181037701221892104) (lf 101717107974297) (lf 101717107974297)) (lf 1810589) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 3522833) (lf 1204363) (lf 1204363)) (node (lf 1269899) (lf 7379454321087469649950) (lf 1269899) (lf 1269899)) (node (lf 1466539) (lf 82472901722126) (lf 1466539) (lf 1466539)) (lf 70925010280529)) (node (node (lf 92918464454789) (lf 3227975) (lf 92918464454789) (lf 92918464454789)) (node (lf 57728185999399) (lf 7896026213243641315372) (lf 57728185999399) (lf 57728185999399)) (node (lf 14430036103) (lf 127556637229126) (lf 14430036103) (lf 14430036103)) (lf 16577781927)) (node (node (lf 10671480967) (lf 7895891089861657165840) (lf 10671480967) (lf 10671480967)) (node (lf 16040452267) (lf 117661166649416) (lf 16040452267) (lf 16040452267)) (lf 14430150867) (lf 16040943791)) (node (node (lf 30238650327059) (lf 7822320290746845429784) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857885867424759956) (lf 1044926383417786406) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 53332287332377) (lf 1112522164304265398))) (node (node (node (lf 13221568645) (lf 3359007) (lf 13221568645) (lf 13221568645)) (node (lf 122606218043535) (lf 109961766567966) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564735) (lf 135249863294996) (lf 1564735) (lf 1564735)) (lf 1594336947366314084)) (node (node (lf 80396297311661228071944203) (lf 3375457) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 128104447402121) (lf 98967723868206) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120437257) (lf 140751984918616) (lf 44535120437257) (lf 44535120437257)) (lf 132506789159081)) (node (node (lf 79724123619464) (lf 92368640737296) (lf 79724123619464) (lf 79724123619464)) (node (lf 16174653609) (lf 1835104) (lf 16174653609) (lf 16174653609)) (lf 119311307530389) (lf 132507192107241)) (node (node (lf 118208171532435) (lf 6641584557038233780252) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091735) (lf 90169080578056) (lf 105015777091735) (lf 105015777091735)) (lf 977398781112287384) (lf 115457138711704186097745982))) (node (node (node (lf 2617434119) (lf 3326247) (lf 2617434119) (lf 2617434119)) (node (lf 99517413499013) (lf 94569274638376) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325151) (lf 129753378816036) (lf 17114325151) (lf 17114325151)) (lf 7852564549)) (node (node (lf 95118293049483) (lf 3178861) (lf 95118293049483) (lf 95118293049483)) (node (lf 15772000427) (lf 123156980039726) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 8560262117887677497380) (lf 128106595131529) (lf 128106595131529)) (lf 1639371844329750628)) (node (node (lf 29139004465157) (lf 109960827043856) (lf 29139004465157) (lf 29139004465157)) (node (lf 16308936883) (lf 1044920334828765192) (lf 16308936883) (lf 16308936883)) (lf 9003002017000365523092) (lf 16443662547)) (node (node (lf 31337759301641) (lf 9371729701549977747484) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653868811560468630) (lf 7305658325498614562824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1728667) (lf 17249067233))) (node (node (node (lf 22541129293831) (lf 3522875) (lf 22541129293831) (lf 22541129293831)) (node (lf 10847144912193109417990) (lf 9371846801737359360040) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125358554284229) (lf 127555697705016) (lf 125358554284229) (lf 125358554284229)) (lf 7986815079)) (node (node (lf 9961448974183116652550) (lf 3449251) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 15906218149) (lf 131953475846196) (lf 15906218149) (lf 15906218149)) (node (lf 130856783528134) (lf 1098987168514834502) (lf 130856783528134) (lf 130856783528134)) (lf 62129856929839)) (node (node (lf 117108525670533) (lf 85772107743256) (lf 117108525670533) (lf 117108525670533)) (node (lf 93091568025198314593222676) (lf 15973179502) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 119311441649815) (lf 69826975260759)) (node (node (lf 119307280490633) (lf 109961632350236) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717040857240) (lf 1071931485487497224) (lf 101717040857240) (lf 101717040857240)) (lf 6510338079) (lf 3490055)))) (node (node (node (node (lf 1409359877) (lf 3162391) (lf 1409359877) (lf 1409359877)) (node (lf 103914386137229) (lf 94568603549726) (lf 103914386137229) (lf 103914386137229)) (node (lf 499765) (lf 127552879132686) (lf 499765) (lf 499765)) (lf 12987084341976450662480)) (node (node (lf 110512261111941) (lf 3244363) (lf 110512261111941) (lf 110512261111941)) (node (lf 57727112224777) (lf 7822320301741961707564) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453701) (lf 140750776959046) (lf 44535120453701) (lf 44535120453701)) (lf 62129453998121)) (node (node (lf 1187857) (lf 6715317483540607893520) (lf 1187857) (lf 1187857)) (node (lf 12819226767) (lf 8855392028460266979400) (lf 12819226767) (lf 12819226767)) (lf 14430134419) (lf 17114718383)) (node (node (lf 84023517546404981246148614) (lf 1245208) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 972885282054144068) (lf 1499191) (lf 1499191)) (lf 123709622509781) (lf 17248985325))) (node (node (node (lf 11074183301) (lf 3490079) (lf 11074183301) (lf 11074183301)) (node (lf 999903581552459918) (lf 1294366) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1040447) (lf 10066984982) (lf 1040447) (lf 1040447)) (lf 1925351)) (node (node (lf 11476787339) (lf 3539297) (lf 11476787339) (lf 11476787339)) (node (lf 101716168319113) (lf 100067235512366) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333810761) (lf 140753327095916) (lf 57730333810761) (lf 57730333810761)) (lf 1049465172316979368)) (node (node (lf 12013707411) (lf 7822194185559232315408) (lf 12013707411) (lf 12013707411)) (node (lf 131953073684648) (lf 117661971955796) (lf 131953073684648) (lf 131953073684648)) (lf 134705007239381) (lf 16175194345)) (node (node (lf 118209782210711) (lf 7822176177757792567324) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669463) (lf 108860778528776) (lf 135802102669463) (lf 135802102669463)) (lf 761931) (lf 141304358887615))) (node (node (node (lf 9597689991) (lf 3359023) (lf 9597689991) (lf 9597689991)) (node (lf 810742502202318980) (lf 7895990182247599030312) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1441222253663977528) (lf 101166210285606) (lf 1441222253663977528) (lf 1441222253663977528)) (lf 15906709733)) (node (node (lf 95118293049477) (lf 3162479) (lf 95118293049477) (lf 95118293049477)) (node (lf 1053937981860438154) (lf 100067638165556) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1044945627757707400) (lf 891803991053746214) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1639370194860933164)) (node (node (lf 99516071190675) (lf 131951059927056) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 747682760227078164) (lf 1482805) (lf 1482805)) (lf 65426915254343) (lf 1108019665060905138)) (node (node (lf 48929945329673) (lf 7822230220953321111580) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825655849) (lf 9445480638052814864392) (lf 3825655849) (lf 3825655849)) (lf 6510321749) (lf 3162371))) (node (node (node (lf 40134926082057) (lf 3440961) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875364007) (lf 116559507521576) (lf 127005875364007) (lf 127005875364007)) (node (lf 125358554259588) (lf 140749837434936) (lf 125358554259588) (lf 125358554259588)) (lf 7449927719)) (node (node (lf 96216999387275) (lf 3359103) (lf 96216999387275) (lf 96216999387275)) (node (lf 130303739076749) (lf 8855337975369133785142) (lf 130303739076749) (lf 130303739076749)) (node (lf 130856783495310) (lf 1062968266563715152) (lf 130856783495310) (lf 130856783495310)) (lf 69826438291503)) (node (node (lf 7822122132367603810436) (lf 92369177608216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 99517816152213) (lf 16509788278) (lf 99517816152213) (lf 99517816152213)) (lf 8191327264458147414166) (lf 13798700558169410289718)) (node (node (lf 972861642219094152) (lf 131951865233436) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516157) (lf 78074720927756) (lf 516157) (lf 516157)) (lf 15101321431) (lf 3293449))))) (node (node (node (node (node (lf 155659) (lf 3244301) (lf 155659) (lf 155659)) (node (lf 237595) (lf 116558702215196) (lf 237595) (lf 237595)) (node (lf 1564861) (lf 108861046964236) (lf 1564861) (lf 1564861)) (lf 17114587351)) (node (node (lf 79791760605869320014209030) (lf 3178821) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1035927981128999046) (lf 95669054717996) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12027736550504451858438) (lf 129755526299716) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16577798375)) (node (node (lf 96217938927759) (lf 3506559) (lf 96217938927759) (lf 96217938927759)) (node (lf 61027123585063) (lf 139650191573046) (lf 61027123585063) (lf 61027123585063)) (lf 62128917192721) (lf 16175194347)) (node (node (lf 1237015) (lf 7379508360984463310872) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 891802896575283236) (lf 134702591025317) (lf 134702591025317)) (lf 1777753) (lf 140204310323415))) (node (node (node (lf 4630618117) (lf 3424537) (lf 4630618117) (lf 4630618117)) (node (lf 990895282651873420) (lf 98966650126366) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094009373) (lf 91269397528596) (lf 4094009373) (lf 4094009373)) (lf 1153045214564942040)) (node (node (lf 7379382255801213173892) (lf 3391829) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 92919941079177) (lf 139649520484396) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874311) (lf 16375513168) (lf 57729796874311) (lf 57729796874311)) (lf 13282160193960348811304)) (node (node (lf 1224988445433233416) (lf 6641539514444890226704) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11745468585) (lf 139651399532616) (lf 11745468585) (lf 11745468585)) (lf 64327403610133) (lf 62129856913489)) (node (node (lf 87421443301511) (lf 131951596797976) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424633258023) (lf 1153049058358591592) (lf 65424633258023) (lf 65424633258023)) (lf 119311441666201) (lf 140753864851644))) (node (node (node (lf 1006706695) (lf 3309861) (lf 1006706695) (lf 1006706695)) (node (lf 10773132750418941878276) (lf 117658348077086) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 8523341871) (lf 91270471270436) (lf 8523341871) (lf 8523341871)) (lf 7315726437)) (node (node (lf 24740957888523) (lf 3342691) (lf 24740957888523) (lf 24740957888523)) (node (lf 15637749897) (lf 117659421818926) (lf 15637749897) (lf 15637749897)) (node (lf 128106595147973) (lf 140753998184566) (lf 128106595147973) (lf 128106595147973)) (lf 16040960235)) (node (node (lf 1220629) (lf 6715425569931664982032) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 139652339056726) (lf 1466419) (lf 1466419)) (lf 134705007206597) (lf 17248952553)) (node (node (lf 7896026202252887867526) (lf 6715389547731715719196) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505322663) (lf 140746616209416) (lf 135802505322663) (lf 135802505322663)) (lf 1810643) (lf 1148553160883421374))) (node (node (node (lf 11208351879) (lf 3408183) (lf 11208351879) (lf 11208351879)) (node (lf 1368103) (lf 7379517376979811090472) (lf 1368103) (lf 1368103)) (node (lf 1459212463588810756) (lf 134151559610406) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 15906676933)) (node (node (lf 774704907278172292) (lf 3482023) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11068532865973856059404) (lf 116560312827956) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1925323) (lf 9002902928456405270596) (lf 1925323) (lf 1925323)) (lf 16175177957)) (node (node (lf 86321931657349) (lf 117657408552976) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339638464533) (lf 12349300792) (lf 31339638464533) (lf 31339638464533)) (lf 103366625961301253300994070) (lf 16443662549)) (node (node (lf 10330573028832560971784) (lf 100066027552796) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 3825541145) (lf 9002893888271801679880) (lf 3825541145) (lf 3825541145)) (lf 15101304989) (lf 3260675)))) (node (node (node (node (lf 1204357) (lf 3408145) (lf 1204357) (lf 1204357)) (node (lf 1286299) (lf 131951865233436) (lf 1286299) (lf 1286299)) (node (lf 1564851) (lf 129751768203276) (lf 1564851) (lf 1564851)) (lf 17114587295)) (node (node (lf 110511187370119) (lf 3342661) (lf 110511187370119) (lf 110511187370119)) (node (lf 22542605918217) (lf 98967589650476) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512007) (lf 140750642741316) (lf 13490512007) (lf 13490512007)) (lf 16040911047)) (node (node (lf 10671480971) (lf 6641512492847125954576) (lf 10671480971) (lf 10671480971)) (node (lf 11142328850567594852366) (lf 131953610063926) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 12396716473473078722576) (lf 140203907735727)) (node (node (lf 47830836387863) (lf 100065759117336) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702322458773) (lf 882796796832153638) (lf 134702322458773) (lf 134702322458773)) (lf 53332287348761) (lf 1144050111280365782))) (node (node (node (lf 9463472261) (lf 3440925) (lf 9463472261) (lf 9463472261)) (node (lf 10551960982613777399830) (lf 9371765731446508404766) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12684992669) (lf 9932767252) (lf 12684992669) (lf 12684992669)) (lf 843877)) (node (node (lf 7379454317793767399556) (lf 3178841) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15637749927) (lf 117659287601196) (lf 15637749927) (lf 15637749927)) (node (lf 57729259986953) (lf 129756868477016) (lf 57729259986953) (lf 57729259986953)) (lf 132506789388489)) (node (node (lf 9731956877) (lf 6641584550441164013584) (lf 9731956877) (lf 9731956877)) (node (lf 16174669993) (lf 139652204838996) (lf 16174669993) (lf 16174669993)) (lf 102762974726248130400518164) (lf 70926084153425)) (node (node (lf 118207768879239) (lf 86871887822876) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104730989123407855638) (lf 82472499068936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 123709622395033) (lf 2089087))) (node (node (node (lf 1543626759) (lf 3227943) (lf 1543626759) (lf 1543626759)) (node (lf 99517413531813) (lf 6715389554328785485864) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325175) (lf 11006509092) (lf 17114325175) (lf 17114325175)) (lf 7852630117)) (node (node (lf 9887652990688889487364) (lf 3228009) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3154485291) (lf 9371900848231422787630) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147913) (lf 9445480653445977653284) (lf 128106595147913) (lf 128106595147913)) (lf 1071986469458493610)) (node (node (lf 29139004497941) (lf 100065222246416) (lf 29139004497941) (lf 29139004497941)) (node (lf 11289920813158069854226) (lf 738675560167014408) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 8117540287063797563540) (lf 7852679219)) (node (node (lf 13745439023113) (lf 95667980976156) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 8560027915313891016712) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1827019) (lf 8658083937))) (node (node (node (lf 13356032135) (lf 3359035) (lf 13356032135) (lf 13356032135)) (node (lf 10847144912193109426215) (lf 7896107275837910876200) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 125908377215173) (lf 108863999754296) (lf 125908377215173) (lf 125908377215173)) (lf 15369543845)) (node (node (lf 25840603750411) (lf 3252619) (lf 25840603750411) (lf 25840603750411)) (node (lf 95119232770189) (lf 139650057355316) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040681615) (lf 972886377069412422) (lf 16040681615) (lf 16040681615)) (lf 1080994218402152620)) (node (node (lf 117108257235077) (lf 6420169582758764707864) (lf 117108257235077) (lf 117108257235077)) (node (lf 64324987297813) (lf 14496784472) (lf 64324987297813) (lf 64324987297813)) (lf 122610110881991) (lf 16443416757)) (node (node (lf 119307280507017) (lf 109961632350236) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107875993) (lf 9002902895471056437256) (lf 101717107875993) (lf 101717107875993)) (lf 1826911) (lf 3482023)))) (node (node (node (node (lf 80273610948740) (lf 3391763) (lf 80273610948740) (lf 80273610948740)) (node (lf 1286173) (lf 92369580261406) (lf 1286173) (lf 1286173)) (node (lf 1466523) (lf 101164599672846) (lf 1466523) (lf 1466523)) (lf 12986944728738600517712)) (node (node (lf 110510650499205) (lf 3260743) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727112241161) (lf 100067101294636) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503777927) (lf 130855172161606) (lf 15503777927) (lf 15503777927)) (lf 15503777959)) (node (node (lf 11745222791) (lf 83572547584016) (lf 11745222791) (lf 11745222791)) (node (lf 12819226791) (lf 131954818023496) (lf 12819226791) (lf 12819226791)) (lf 16309199059) (lf 17114718439)) (node (node (lf 47832447049751) (lf 109961363914776) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002839869819446395028) (lf 1153012774474874918) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 48933972287513) (lf 1144050110474928310))) (node (node (node (lf 10000375941) (lf 3408159) (lf 10000375941) (lf 10000375941)) (node (lf 855771350710796430) (lf 116558836432926) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516151) (lf 140747421515796) (lf 516151) (lf 516151)) (lf 1892581)) (node (node (lf 9597722763) (lf 3408225) (lf 9597722763) (lf 9597722763)) (node (lf 12416524453) (lf 98967723868206) (lf 12416524453) (lf 12416524453)) (node (lf 57730333745221) (lf 135255500439656) (lf 57730333745221) (lf 57730333745221)) (lf 1080992019110461640)) (node (node (lf 1543675923) (lf 8264898028930557345808) (lf 1543675923) (lf 1543675923)) (node (lf 16174653585) (lf 1966192) (lf 16174653585) (lf 16174653585)) (lf 134704470319301) (lf 141303419363565)) (node (node (lf 118209782145171) (lf 6715371533333206204444) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505339063) (lf 91268592222216) (lf 135802505339063) (lf 135802505339063)) (lf 1008925627771322520) (lf 115457101795695841518534718))) (node (node (node (lf 4764917767) (lf 3457321) (lf 4764917767) (lf 4764917767)) (node (lf 125906229502117) (lf 9371720700947792756776) (lf 125906229502117) (lf 125906229502117)) (node (lf 1144019320927797406) (lf 134151425392676) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 7852564517)) (node (node (lf 86321394720901) (lf 3195245) (lf 86321394720901) (lf 86321394720901)) (node (lf 11745452171) (lf 131953073193006) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906121) (lf 8560118003799113007142) (lf 128107668906121) (lf 128107668906121)) (lf 13429734148749317144620)) (node (node (lf 46732801187861) (lf 7822320286348798918672) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 10403020812) (lf 12282388627) (lf 12282388627)) (lf 9003002018649834291348) (lf 16443662515)) (node (node (lf 48929945346057) (lf 6715425576528734748700) (lf 48929945346057) (lf 48929945346057)) (node (lf 1515577) (lf 747672310303211528) (lf 1515577) (lf 1515577)) (lf 1663131) (lf 141304358904033))) (node (node (node (lf 40133315338247) (lf 3350935) (lf 40133315338247) (lf 40133315338247)) (node (lf 100617059377319) (lf 117659019165736) (lf 100617059377319) (lf 100617059377319)) (node (lf 116561655931012) (lf 129754720993336) (lf 116561655931012) (lf 116561655931012)) (lf 7047274567)) (node (node (lf 9961448981879765196810) (lf 3187075) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 12684992653) (lf 139650057355316) (lf 12684992653) (lf 12684992653)) (node (lf 122059348295822) (lf 1107994367903793222) (lf 122059348295822) (lf 122059348295822)) (lf 69826572574823)) (node (node (lf 117110136348821) (lf 86871619387416) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973740197) (lf 16375832692) (lf 101716973740197) (lf 101716973740197)) (lf 135804250415255) (lf 69826975031351)) (node (node (lf 119309428007061) (lf 9371846795140289593372) (lf 119309428007061) (lf 119309428007061)) (node (lf 833265998702641304) (lf 1098953083654373384) (lf 833265998702641304) (lf 833265998702641304)) (lf 8523604055) (lf 3178761)))) (node (node (node (node (lf 2483101701) (lf 3211543) (lf 2483101701) (lf 2483101701)) (node (lf 121506572181645) (lf 94568603549726) (lf 121506572181645) (lf 121506572181645)) (node (lf 499757) (lf 135249460641806) (lf 499757) (lf 499757)) (lf 12987084341976316444752)) (node (node (lf 92919001391241) (lf 3293515) (lf 92919001391241) (lf 92919001391241)) (node (lf 57728185999369) (lf 7896107278036934131756) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166964805) (lf 14496235600) (lf 48933166964805) (lf 48933166964805)) (lf 13282160193960349040712)) (node (node (lf 9346855575561) (lf 85771570872336) (lf 9346855575561) (lf 9346855575561)) (node (lf 16040583343) (lf 116561655005256) (lf 16040583343) (lf 16040583343)) (lf 1089988771796639890) (lf 9372026984762366017710)) (node (node (lf 84023517546408279848181766) (lf 139648178307096) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 31339772796967) (lf 1044942876092203076) (lf 31339772796967) (lf 31339772796967)) (lf 119311441764553) (lf 17248985309))) (node (node (node (lf 13221666949) (lf 3178789) (lf 13221666949) (lf 13221666949)) (node (lf 8191210140077751713934) (lf 139648580960286) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309039) (lf 118757322850326) (lf 4228309039) (lf 4228309039)) (lf 1990887)) (node (node (lf 13624270987) (lf 3162467) (lf 13624270987) (lf 13624270987)) (node (lf 128105521160357) (lf 9371765740242601426990) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933703852041) (lf 135255903092846) (lf 48933703852041) (lf 48933703852041)) (lf 1080992019110232232)) (node (node (lf 14161191059) (lf 94567664025616) (lf 14161191059) (lf 14161191059)) (node (lf 1080959579624636560) (lf 9371909876321398472788) (lf 1080959579624636560) (lf 1080959579624636560)) (lf 121510599237781) (lf 17248952559)) (node (node (lf 118209782145159) (lf 7895963154052764991516) (lf 118209782145159) (lf 118209782145159)) (node (lf 100617327796375) (lf 9127460872) (lf 100617327796375) (lf 100617327796375)) (lf 1007711) (lf 1153061708850118878))) (node (node (node (lf 10134560903) (lf 3457327) (lf 10134560903) (lf 10134560903)) (node (lf 1026919682631073957) (lf 95668786282536) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 175930450886716) (lf 107763280150566) (lf 175930450886716) (lf 175930450886716)) (lf 16443580645)) (node (node (lf 6346382602072256233604) (lf 3244399) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1417261) (lf 109963242962996) (lf 1417261) (lf 1417261)) (node (lf 8560262138234951729288) (lf 8560262118987189125158) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1639371844329701420)) (node (node (lf 117108257235091) (lf 1179664) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339638579237) (lf 1044920335634071572) (lf 31339638579237) (lf 31339638579237)) (lf 48934106488855) (lf 2007157)) (node (node (lf 48932092846101) (lf 7896017197248293535772) (lf 48932092846101) (lf 48932092846101)) (node (lf 3825655833) (lf 828737103596027912) (lf 3825655833) (lf 3825655833)) (lf 6510321693) (lf 3187075))) (node (node (node (lf 79790579942186610048679940) (lf 3473729) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875298439) (lf 8265105207707556298792) (lf 127005875298439) (lf 127005875298439)) (node (lf 1630279) (lf 108864805060676) (lf 1630279) (lf 1630279)) (lf 7986798663)) (node (node (lf 9731956875) (lf 3383707) (lf 9731956875) (lf 9731956875)) (node (lf 8707709974640019669132) (lf 109963377180726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071978770662473870) (lf 1071975465952673872) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 13503584177088541573222)) (node (node (lf 7822230220957885309074) (lf 6420241640352802766872) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702322573461) (lf 17181139072) (lf 134702322573461) (lf 134702322573461)) (lf 9076798002144061571222) (lf 13798732086115580952630)) (node (node (lf 972878684850667668) (lf 1277980) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 499763) (lf 81373255860236) (lf 499763) (lf 499763)) (lf 1843423) (lf 3326217))))))
set_option maxRecDepth 524288 in
private def p28172 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22cc4294ddb8d1a1ee46ed8e518c821c7a727c2f901c5393632386a48ae315c42b685d89c971a94724cda91195391e32a852308d5160e44b84828b0316042e685829c8b168428a857e9c871d4c33586429c8314942354e3f8b6e122c2d94db38cd615046d948d390ee234c3504e3d8cfe15942434e3b9c02013471cc8d11c6f02143fec8b30ff938d60f7805f015538ce34983d380c612621e8c3d1081e0f4a718c02f025a1e5a717c65f0d7938b61d1829504e636ec353480d91de2032715c63f1c5315d424c4e27801e002c0e04e258016070a711c63f0632019c1424e218cf201541394851826e07441d08273033a214470fc8e110410e6e16484d701590e5e1cd8409072d3876104879b0be611243d98d13045d386e302848b0af538662f185fd0c49352e0378d4a9c2f06ac304857e9c2b05ac2f585509c2717fc3144e118c161c343df4d5388a6354a618c5c5089e1f0a0e4c1c91852077463941c983b6078461841c58392004c0e24e0f9c1e3844629829918e9384614e829f1891383e5e18bb905362ed2706c03904b9382e21d85f51b2938261f3898a9c0f04ec0bd4e058bca1f64314485b91ce216a701c4fd09ea02fc08d4e018cee1a926ffc2cf061d37f633782648a7314e42ec4dfb8d8e1c7a6fcc0b701bd37de08780169beb113422882889be7112c1e54df18276070a6f7c6371bdb18e438f4deb99fe33ec3918cfc9a470c3c3cd8d229bd321dc4694de7804a0b841244de5827606026f1c1770729378605b811a9bbf18142ec4797816e038a3c9c7930c7e1e5a6ecc1631bb1377634a82888c5b17142e484f48477183411d462b8c5a1714315487592121014442887491eb0ebc481886991ea21a26edc68d0f721e426ecc5eb08c108f6228823c844f083c1134dd78c0618926eac0b701c1374e28b875c9ba30b4c00b4dcf8f721c7a6dbc04d1b6d37361d182728fbf1fdc3ef88910909372e34184849b930c7c3de871e9b8f016424348eb91c223aa6e2c3510835370e1cc83fa9b8334943fb4dbf828615b428f4841908236f647c87f89b7734944654db99b5222826dbc485010636d644888f70fed36ce269803508f536c634286b89b5f002441f88f70fb936b6446824c9b5710e422d4da991ee22426d3c05f014d369632584b308d1368e2ff86249b431d542ec4d9f86ce1934014824a9b3b192c25b86a490d70fa442588f710d5366e16880bd023536663b787a89b2f04ec0be40e98c1e11543e240e581ca00340744d2b889a34aa6cacd8b0c31364e303878b0f8536461048441031a08ba6c7c76b0ece190a6c6c61b1b17117c6c4c8b9117622026c3c21104750af62b487ed107106163d487ab0ea61994321417f82fe003c0c240af806619b41c382bd04c502b6057800b0159361602f80ac8fc700fc23b47e180121f8c3f04d838c361ed46c0cd111169209e47a88269adb114c3e34d558cc211d26a3c3b905660a1a03ac04d024a01d464840778c9a092203ac125009230f4092804d008e01d460c8d55194901d6092807500ee012c02380450002306463083190d2e35ec6a8828519420ee4151867318e2313c3268d470d4a320446687e31082092c124836706d20b846178ca7194600fc2a58d6c9aff113c3e04d7d8a8a16ca2a3c78b0fb514de29b85470bb135ee34582af050935e61ac841a9aef0d441e6486d9ace21b26bac8f7119535ce23189fe9ae3010400b4d6f8cce11d26b6c66708f935ae6b586a491bb23dc46e4d6b9ace23326b4c66f008211e26b3c8f91081359609e841a909300f41c781808fd71fac4244d63802e030610a80c09ac30c5c188841a9ab300540e548359ab220d26afc2890d221a543e34d5d8d2a0a1a6adc13b0381342e2f38d0a9ab323fc45a4d5782ea058c00b416f82be05bc00b42258bd608926aac4f3192108f63068211023208f26a9c60b0e3a1f126a8c6970511201e47788069a8f19cc6a3481b91c2206a6a7c0010ca211a46a4cd490da9236647788d89a9b23e44444d4b8d2e0a1a6a4c8d911de222a454c8ff115122b640988b690b323ec42c48ab917622b23f6c7ed1155238e10788e2911b2234459884691c717b44714d478002192c23486a51a8b222447c88cc91c710cc113473191c61cc247ec6870d6d1b0631b87908d7f1afc31b86c091cb1a343c848e391fa23fc47147ef8fde23926a1c3d51a8310541924d31886e34c269fc7ef102204a2416c87b102723ec41647f18fe2204a69ec87b10c723ec4314d3b8a2215a269cc3511a6f0b44214841a9a6b10ac0b484609a67089c111842b030134c61a483ae9a5f0fbc1014d2d82e20812695c211035208ea694c66b08f5349e41f8d2591ee212a686cd0d07f9220e484845b0fe71fcc44148bf8fbe22fc31a4d238f6a241442fc8e710bd217647f885c9a4304ec00b4d1f842208f268ec5150aa1346e12982ca9a33082421d845f0462345e43c8d1591fe20d2689c907107b22ec41e4d1191fe23f2687c45f1a1b23f447f88789a1710bc1134d09887220ce210820708be0324440821b0fe220ca407c2070192086c094882d11f6203a231caa50192257a112c20f02d60892230c20f04490ff623183fd08c1341e10385df08420862682c2090bea10ec117461f8146081230ec61f0b721872681c3df086e118220cc6cf08321762680c4e709e9) (q (ReplayFast.packedGroup 6 0x382798c35302893cbe39d86b69e5b0ad403080a89e571a1c7504f2986ae0512793c80d0fc93c962e786249e470ab40308dc89ac7218444546a9847217346b146a78d5218bc3534f218c0608e2694c54b1a513c7e3a386be9e3b018c47b4f1b8d0a13e2787c0351e1d358e11b8239081e10442e781451ac53c66307823e916322c427c4d438896350a78bc60d04713c566a684669d333a642344f139a8a3c2a788cf0b0c9600ac4668d4d08d53c3e33084789e1b13a427d4f0b8c961a8a781c68f09313c067298e66871b0e342a64ef58a4a119a76dc66708f13b6628389589d7f17342e984f69d2b1cfc19e4e8d880e0f32742c0d1002d3a0e3018d1e9c77179c1114e2d8e761afa6e4c31b1aeb1a441424d338bc6384a698c60d08aa347a47fc81b001123ee0e181c7089a183468f48f98d2e126247bc689093123c607787e091df368c2ff8d7491cf074c74248e185563b6a46bc6791c5923262578e3a918f083c699480f884e203a462c0591d19230e0338f02917700bc78048b980ba3bd2459c4ab1d7d22c634288d6914b015474143c78cba0f1a44fc0591d29227639f8dc88433081c10c422d841208b2118c2090461086e103821a91330f64698422f841208ba3d8c79b0f611ede3cd87b68f671e6c3d947b58f361ed2442c4b71db12056442881480b722ec02d4877917622e2414c8bb10511ffe43b87fe8feb22cc3fa47e991661fa2439c8b311312026459880890af239c42b481191ce20422e1c8fb0b851f9e47d87e6827323ec09c40b591fe02d2432c8ff10c921c647088f089cb23bc272486191de22921a7c8f9069d201647c88048fbb23dc3ee465b9192196a31ac8c70c69205e46286349003230c31a45c39162170a272c89d09c91fd644f84e4880b21cc20247e790e210121a7c861069d04e640b8138816b200405a405b8fea016a004c7e700111f963f280088fbb1f7400447e98fd20022743c20f1d0d39ee0298e7a9cab07dc72a4e198b3a3862715c06d1c550e6e0fc839a9ccf01647334de78ca6379a6e5c0591b95367e14d8d9e9a17083c685414584260512110c20f0441088e10782228453083c1144239842208e211fc211047d08de10882369abb01ac6ae4ebb8c163aea759c6931d65351e0358d469cdf019c7374d93889e364a6a8c06f1aa13c2620a841107993c1e28a857a9b0b0ab40988d849e0b068400b4f03855a04c40544f0185863bfe09980a49dfb03ec00b4ec385623b0a77dc6791dbe09ca77cc061055a0c641424ef78b9213ea77ac2c302620292779c7230d3d3bc60988e5a9db300ac76c4eef899a15cc7194eed806a1362775c5c51aeb172427b484b8cee212c6ba8e009dd3199c73f4d39889634e2768c35d0301215643b885491230a54768484b909622441398487073a15640e34ee78762106a772c11b067637841a180bd1dc71d1417f4ee19b761a8a739c03509a638d21b5c29506d5208e3be8e7310453b7e6dd86a49abb0f246ae4e499c921a8a76ec5d30b093b6e143828507623582453c8fb114d3b663258e409daf0aac7614ebd80961a9475e8ec89dab20b422c41439b4217640a1851e8a9304fc2ec45398a9214e2769c6490d493b4633c8e809d9f10b420d47df8cee1f7a766c11f0105377603583c91bb93b2e33b84849d9300740ee80849d8f044400b4ec58abe121a761c3b91a953b0605d85d89d7f192470043bb8d2a0eea6f4c7ff1bd21a8a75ecde90ffd3aee38e8d6c9d731dfc0424eb7826e074c0ce4ead83e63ab2714c06d1c5114d629a85d89d6b13c42ec4eb380da15e424c485180aa214246bc2c711ad360e2f98d829d63164c4d148d78e7a1aea27ec8f911ad13e627c85cf09f9202e47b880a91bf23bc46f4eaf83ea3ab601880aa9d5715042da4e658cc23992754c0b101e93a9e3eb86010c5139962a18e6490df23fc437840490431a244104ea58c7a1ae2751c2f702693a863a9878e9d3f3a2473d4e9d9d2e0202746c55f1d193a6e32e86c70e6a1bba74cc62f09093a5e3ff88771136120a746c2930d063a3474ac3a11ccd3a4e02a868110a13a460fa88af8062029a2cdc89111ee22bc2cd4e6180b239847334e8f83d202aa2abc5450b6d154e2a985c70aad398673088549d1b394c2434e8b890a3a2607a880d11293a1e2f582229cc7174c2e7857a9113222447c80591cc53a160158525026e11ac0ce8887103b23dc40e4e838c5e3a061d082729cff00ec23c438386f60c4c20d437987060de420d423b8476378273ec137033938a634484cb1c5139be18c8d7a9ca7394c44c48218cc239ba2c1c82111c2160a73dc67b090939e62f28da29cef1d5c20d43c7855e1d0c35c43c187820f1c20d4e75898e1aea739c87711e5230647c88c10c6923b647b88ec9ce31a2426386610d79398e4498dca9b9b398c04040898d023732043c08700020222737c4c70d6d0eee1dd82869b7b0084235477f9b7a22223bdc77f0c661dea736c0211c8d39ae34083ab04e5399601f8e649cd31a2c15787470d71399e34182729a8f1a2c6a34e6589a211ea731c7ff1cc321dc44d8dca9cbf19fc2ae84869cbb0c6c6bd4e5b83f20b0c0564e2188aa183c6c348d391a21a92435c8d310a90dae1d0836b10d6388272cc00b0cd6150423d42f785ee0bac20d4e579a9a224a72ac00b002615141c481809ca7) (ReplayFast.packedGroup 6 0x10cc23050778bca41da84ec6950505051628e8144a137019c14050998bca384a84bceb311f20f3284ac6f9212711242fd87b4a12305740b68016a11f13a4060508d8cd20982805c66520161bba728c63f1ca1422e2f38da2a1131d647b7508780d60a02842c5e71c2540c62f1903086e3100c1b850838cda19a43d65081859e0b9a83fc4330f5541f62198224a0f7125c27c50798bfa18a283bc7d91c2541b6274906c8fd309ec6f946e98fd2205a371c6e90dc6190a83ac43d0f6515a64558568a05f10bc06d822102b6059c81785c90116005c6e88131018141662189058a0df0364837507387c2116a838c6f90f6941be0698016a0db03fc060506b8cce11ea834c773030e0f42833c5e720cd189e30087d50c4d419e6858461006e03540ad8016a0cb21a441c50598bca4162831c66b08f141861418d510e2e13e282fc6910505415e2179056a0bb34443da505b8a32051282cc7d92089415e2f3902ea0ab093c1c950538a2a15f2828c0db11c5413e2498642a09b16946d1504b82e20e52824c5e3208f16ac6d147318df21cc2822c6eb0f551cc639887b4a087180c695504190be0c32819c451206540fe22487b31a2608c26d0cda10ee140f63bb8b44a077053c10c50399c4e38d281bc17708c114ce29985d8a06b1ddc3d950318bfa40c2819c1071d0540c62ce8626915722ac483502f81b6089a412c813104940b62a8854d007e3b6a815c03d04b931160c38773079d2f562f382269767204441d4bb1988a2ecc02c805717612ece6228bd500aa2eca622c049009601346224487809612b434180851b6a121a814c1e91be1409e331902580660982811cf1d099e06c40554f1d899e3c7273ac6611ce940867ec836907d1407e0ed8fb11082021a80ec0370306083c10f85d89a430194690501b8d0609c280cc7711d9f0d447674f6f827a0d6a144c06705111016326801f0ff21fdc6b38d2500ee092c7b78423059e101280bc6091b0d01d60428075010d101633c804b1ede09cc1a4843f061e217c20250159d72391a79fc5291e7d404e08e8db69aeb019c6ba50118ffa2344807c6790d49403601b8e850305402e3208770a013007425c8e4091e300e413041998fee207469287f9074204dc13688f103313fb63378feca00f132c35f50059082092a7efc03d1fbd3b4632c8ed0a0071d5c1ad4f918cde01047c85001807a0e2c12e842f1c0d3ffe01e866d071e098a7fec03b08ed3fee00e81db11913fe6337804108f93fde16e841a9feb00840424ff38c8218e43b84ecd8036011c7664ff18aea131447c4fef856e0e1c1314fed808211ea7f5c01b0ce604946f4c7270adf37a4041456b8ade15ac2ec481b9036092a469c7fd11a53fa60f080869fcf150c3f14e498ce639227f2c2491fc70b7c3cb4fe180823e4a694c03f1a513e4e1548f929f7b19847de4eb589da3ad27efc2bf0cc63f761c282629fb30da47ec4fdb8cbe1ada6e0c67d0036047c6e04fd98cae092a7ebc65908d13f5633d801b024a36da7e9c6890d7521b61a883ce87d321b41f4481b903605627e8c67d04e13f3e7a387f69f9b198426886bc9f970f441d08a669f9301bc4704fc78cfa012c0918dc18612020c6e082709f8b1a2426586bc9f8701ac7c94fc19f7e238431b826304c20ddc1748d6108360ecc1404fbf85e20e0412e4fbd898e11e27ddc69705093ee6174841a9f6f011c73d8db501010bee1c082fa9f6b018405548039006033a6d3c1ef1b4d3ece2348d450d453ec6015836704953ebe26b8033058238d2740c0551d013eb633682629f573dec4664fa986a2112c1e74fa78b8a15fa7d2c663099e3e8e34486bc9a3b05c468e4fa1834a05127cfc05f03da02aa7cec2c1006601847c94f9b8cc609826efc5151bbd3e662e686249f2f00b432c8e4106ce3e5644787eb04953d267a486a285f70bec12e4f2f8d0a3cba446c659049222342354f938d16198c7c8c287050a098c69c82609f1f19bc1304f8d9e4613e27c5c2f304c13e260e98f879d32157c2cd4f8580be07b40524f83806609727c0c6791eff367c3268d6a9efb018415680a49ef7359c125481b903621127bcc03509aa02a27bbc02d0c9a1a8c4668d6704920b7c7184f758c9a1a927b9c87311a23dc633c8f429da300b4235824b0a423b427b7c679052e09c27b6c7e710ce0eba7b5c04b052e3b227b4c69702160a12191c96712d216244b1428986461a441444f1382763bf46f84d75864635d2762c0170366046a29fcf131e8114d629f8534833304dc0e881989d33015c76248a3804e228628688a3114235346d48e989ecf0d441c84f658d2a0a127b1c7cf1c15374e2c7896681f30d646e940f78b9a174c27d400381f2000c07b4f618ba2175c27b4f5f9cae39ea7aec54b08f93d6e23f84f8919f19cc450886111ba233c38086310d3d3d666a2869e8e6b1a1432e87350d7136e66b1850c8a17372c6dc850a9eaf1cf46d84f559126353477ac02b1de93d4e227841a9ea31cfc1a14f4f9026341a7a6c40b044d3d2e323872b0d3d224602a88909dff00bc77f4e49890a1c9c7244f4991963d1e6d48dca9c9719dc242864b1c953d163078d1e9e87192c352416582ca05127a0c0271b493cfe32a846a9e7b064c2434f3b880e0f52793cf2701e93ce634386bc9e6f018415680a89e6b113411b4f338176))) (q (q (ReplayFast.packedGroup 6 0xa2c20685cb0cd20bd487287a90e8a0d12467c28b17162e1c17c828b119e002c5c781c316c22d6a5c5c65d1f8a44325c3c28b119e002c5c781c3041e08540738b6116b619745c24b6180ce04d2467c1c305162d845c782f50072233c19e810b02692e163a18ea5170d2d865b0828b0bae17445c28b899f8a442a5c2c28b03862d6c6e485d10bae246427d4b61838619743348b5e96b72d845ad8b549707042c5bbc03702692d7e5bb8b4c96b32d645af4b8197060a641498b8097072e341478b8296ef2d8c14e8b7096d72e6414e8b8293430a7c4d04b6196c22e541478b8a96c30a5c14e8b8096bf2e6414b8b8c96b72d441488b4e96b30a7c1498b9494a30a6c14f8b4e93432d5414c8b8a8d771d0c34586ba882f0854108831902350f1e0f480a4877719a417e826083870eec0e18b65077b1a2c1e341c383862d9c145828d082d0eee0e1828b16ce2dc414d841683870a2c2e885d5038607340f981f903da0ef44d083bb222215fc5288b5b11f22e6c5b08b6b16de2d645b48b7b00ae397a5adc213042a026c00b4a5183f217440f685d5077615fc2eb8f1d221526860e181ed03f20a2c2e885d514a2268432e84cf220e3c72528d10f13410ef6145805d00c2018c1de89a185162d6c20bca5116c50ef62e885d70e6a13fa0e1c28b14a2105c109821116c2017c0e181c1077a0ee45b18b5b0e862682528c033171d268635f85d10baa133c26b857a882f2d7c01789a10d8e00c40198035170a172c20684170baa2d8c5b48b5916da2e243ce83990aaa29445bb4b8996ea2dfc3948b36970b0a2c46749a196be00bc14589a1119e00c4019840d082e2e141fd879d07312e1e3a1865d0ddd2d763a1865d1fa526865af828b134200c40198b8693432d745af802f0516233c145834316be00c40198035030e0a2c20685d10826172c20b83fb07f20e643b7827d0f3a0f5431486930d0e1e342d989a096bb2d7c0058031006600d414585d10b96025c098833716ba2e443ce86290d7e0fec1fc8d990b6e2e2434983bb13412e260c38413082e2e225c8c40d082e370a5c4c3d50d2e3d825aecb5f006200cc1458b86934326845ae4b87881a105c6e190d707f52d7e5af90ea970b10342e586ef0cca1ea25afc06311723d825adcb6505222dc24d0c5d50b96153c2e881870afa2d6c5af8b8513422e241488ba4970b2e8c1488b8696bf2e141488b9e96b72d7c1488b5a971f0bd48464b5d8baa172c2a785d1030e15f45c98b91171e2d744d0c55f0a4a074c4d051258efe3b227f7c66d1fdd448e44383012245206e32b836f1035448e6928270a24321046cf4d279a4e092288fc4a3090944762a08770a227372427d4f638bae174410a821102360c8427a4ba7841e039248cc31900ce372448c4b97851e020a4b4c969126929461b7852915cd26ee1dc828092d3294406489ba926f17ec11849258c8e0a5c35149198bae174448c48cf8bae174439c9113119e0c6448ccfbb09e9233e88987430e72233c19b8131169a2d5c5ba8b7116ca2db4260804b052e3fac88b86450c922d8c8728b76919f444c3a287430e721c8410a8211123224945bf8b7516e22db45a68b6f0c2a017425e811b0602233c28449258b9617443148b7f16ae2dc45b28b6d16de0a5c0928615126d24662e585d10c52104c3e28587124a25a45a68b5716e22d945b68297024a24624b4c5d70ba202b426684f4924b07e45a6892516da04945ab4925882617443e285870b9618a448c8925174e0a5c5cb492592d21f3c4b64919841e08444928919127224dc21085df1ec5446e68b845c9f7701bc7dd511990f6116288bc4c10c9a0a747f5511590b621fa889c7391fab175c2e884fa974312a47ea46bb8cba1aea462c4ad11892e760eb855f090d2e6e5cd9113094212dc5d04b9b97362e7c2558b9ca2272e8c24f8ba4a223084c10a8035002d443e145910d8bae1744885c73509e9442634586b888cf35343f0814d08cd441e79c857ea20b1a2c8824e5f8a4a397a882c2b30d71440e32e86ef0c7a1ada859c03d21653a2e0298e8aa20300fc70350ff8cea1a9287dc04d053243ea87ec29321f7078404250f98426104c20b82110386072c0f883cca1ef36e423450f588d21dfc04150f38bea430a878c559073a012473ec1cf1cf943be3458284a1db15cc1e750eb8426085400b50e988761172873c6771b6d36662f4842d1b31397e2ae859b1cbd3e4634b806f1f2143961c3825ea1c7164c4ac46cd8d9a1762870c5df2075437e4718037213d43760da81bb002d170e2f9879b040e177c2e150db8a2a167c2a750b3871e42ca86cc6e70dc2190a86bc7690eda190a86ac44d0c1206f46c350d38c7e18dc3b850d18bbe42ea867c44d035208da866c609035608e2865c6090356361a864c44d037208da863c5df217622b430c48158c3a04a440a88bca18b174c2e7857ea18708c4860c8350c3142a62d090a8a17f03ac27f4edd8c0a3b7427f50bd8a2a1814245859f1c3615f470ec773030e387285dc4270192086a85cc105092a13e285bc4330f5114ae288858b0a5541fe2f6907ea13f17b484f50b5883e4202859c66d04c942c62f68d34a15f05ac74350ad818604d2855c7d7214b1c3c8524ae595ca0f6457f50a982d6153a853c7c91c25429622987c4a147179c69a50a18bca18043ea8628a13f) (ReplayFast.packedGroup 6 0xd441e551c39b0e019468f51c1885205cc06e8220a37f37dc11b51bd8b8a172427f51bb8d0e1f1a8dcc48b0c0a13d28dbc02f014d455e3029156a36b17e4224901f032e45ca689c4451a2546ce8d982990526311a8d9cbb7051a2ed28d8d1b1052a0a4c5e151b198ca0a7c5db51af86fa106a8d5cdf706a6106a667c351035246ac5d24bdd99b22f7414c8ccea35b0a6c62351ab879e1a541428067046d3056033806b182946a63b987b6a34f01946cd428780c20a1a689c6f9228e344c8494d3b88a234da37fc58b1a751b5e37f86d6a26317ac89851958c0a113c3c59194a34b17ec6c851a380d63b728d0c00b0501467e75f857ca33b10dc1ef845c9abf183c22a8d5ea3370d4c09d8390a333016424451978f161f1a8cac70d0f8d464e43c83fc8dbf103c1a98df71a3d1b6e27e86318dbe18c436d51918fb631f28c7c7cd1691463630288f88f331a343cc510f8852443c1c8507b8e36005c763907aa3171eb486b82d985b245728abd1570af9462627387110d9d461e88a90b4a30b122c26d40df8076037a8c1cc7718f21c8c63a51818ee638428bfc44f22db1c348b6517d8fa6354a46ac16d07211bfe37f88d4a2f707c46c35179839608028bbc48b09f145d60d784910b0145ce689822e988b419c622822e8e1f1c3c0744d5d8e3a35728b8c2d50835451e2fd9146874f0e9c18647f18fe204aa782c1a71e0934fe69f883aa2df068482d4df7822a37da8b6c60b0f8938562d085151c2945ae22282309d8f045c763411384260d4c69b410d82260432896c25502da0e5a830c0ed088a44b242dd09b20c109a61348c5c9063216c418516980d60a128b3c2150bae13d427d848f023545960b08173002d458e416845e9f6306a47d851619a2e117a6f1c42b1bc53d1668b82309abf357c0338f44821b043400b515f86aa1d72414c82911013576229913305a204647d883271aba0c9217ec42902ee17ac11482fd072d457627386cea2b70d4c00b515987760e62897c789225d1fc63f88880a2af174c27a51559942313c1488c60a2a700ec271515180723e6a8a7c03701c545361138461006e1e5a8a5c29d189d45261aa841aa28f03b4118514586aa0e628a1d10f0731210e46c8842a283446c6c846ff91ba1bfa89fcd1708b13ee621483771f7144f601d847ca27700540e3513980c20a0289bc0bd05b944d61bb841aa267183c22a87c6a26305dc11447198e32190a897c7830c8542ee2f590baa25b17e4118512b887608c2894c44d08353e2e01c8f8aa06f10ac81b5127832e17e4117511f9f1e098401984e2a227123c27c511187ce0ff2887c41505fd443617f82d106851c1e383870b0c8543f621584609fd7181427d419980aa0662398c4470e613f062608fea9147127445142a5854a3f026c1c79b1b052e163418b84924b19e449250fb809643f27e4c4ad21f53f0e34b8fc89d3f014c74f4e49894e3922154c2a91f8514fe259853e9b8301446e04e4b8942392a854c66b08e941c622390709ca717c47294b8b8ce62e2a48cc65712314156026911ea07f1454854503b8bf640fa7ebc425207501d600d80749ed710a482a4f6989863daa727c06f1ed139060128fd6911b00b4446420d80563902105c03b1c9d04e61058138816b083405a436b83a20daa833c5fb20cd407e221901e882f019c20b510b805a3f5a35dc2af0d75406e02c901aa1cb19b48724e758d1239d2736c4b91cd93cfe0158f3ea053017c81450378bd640da313c5e50c4d0bee01c82fa9f7f0adc7df4ff180da3fc271ec0571c793ec63068fb097270dfc5c94b8d8cd62e327c7c0411f1d42de2f690b6a04f0b048134f0f89aa3c3a47cc06f11f137f60208dfca20f112468a8d110bf6419c1178773030e15fa1b8c37105c543e611390df01c542ee2308227016e355a846c1750451419e22487b2a06b09dc6f9501f8bee40d27e9c5e121750e962fd8d151a2208bc1d287b29f63114408c823e9f2b1f3c2f986189ebb10bc8334f358be2177c30c4f19837a3cd215ec2bd045d0e9e68887b50f6217041d3886e9de70f741fe4ee18bf2063c1174ed1821204d2752c58f0c39397e30681091a3d360630c8d810f65394e2c48d3a9c6f183c22a87c29b87362430d4ba5835211341e54ba38e1a03a23e0c4530e1e1f025cfc4551e312e6e01982b9171d2e666fa8d86972b007c32688c8972704f48014b919a9a359c7684b8d807e3d725c5c6471de52e262678f0e970f017c09d81e9038d2e1674c8e531d012dae0368eb316d524661b7824a882f105c19c891897030adc1ca4b6b8aea43e25b0cee104e12d6e1d08efa96b3032454d4b558cb200b479f836f1f292d4e016865904912d4648781db1c6e211a48dc659203d243e32c8fb09217242c48781511235242e0ab815312152d3e41f881d033929460a9824a9083210403b48df8c9611a21ddc03907751c0e46f8702934300f45c748cf80822e3a0e1c1c30516233c4d0866905ea2e145a7891914a12d3e5ac8b5516a20a545a94a518bae26841458b8f0016174488949a1919e070c14585d70ba22d3c48c89a116a629445ad8b5493430a2c0e188cf169e24642eb85d113422d6c5b549a18516070c4678b4f1232175c2e889a116b71aec26584f6969f2e045a78b51051a2d4a467c1c30516175c2e888cf16b62d7c32e8b8896b7)) (q (ReplayFast.packedGroup 6 0x49f42c78599164147768ee8c4892d325a48aa8125176d374e006800b023514f66e989168a6714f42995289995a4a8c3398cb099df161c9538bf1a12208125bac205040605740e54b739662065c2c48b0a96e333bc67d84af17e1216e305885b1eca113c3e34b65995a2f0459e829718c52d5e62482e118ed2d365b98b7516da2dc45b28b4d16ae191c02582971f8144f6333913ca4db4a2450c5135889e1e0c1e64f5382da010a5d5cc1718e204846024ba997562ea47a98c08a183300c5d581211ea7047c5df4ba98242048c5d44cdf80c600cc0544bfd906a08ba5d5cc1917fa04945d54cd79836327c6058c83195a0484259895491af306c631805111ad33562fa90c1045d334694883fd0bea333621d8f4499970a2c1f882ab254933261c0913497c30d447a94bcf83fa0e141014bcb9f1e49b42714bc9979e2f845e58291053a2f225f0cbcf053e0a545e44bcb97960a5c6644bcf979e2f84146829917912f8666b828f17c12f3e6688ccd05262f3a5ecc16d02ba37da49ac50312692f3666a8bcd05220a745ec4bcd979a0a5c6654cd599aa2fec1478cdea54f25f42cc8a72a357084421482e904aa46aa8a1c429007600fc8a152a5934a2cf69528c0a934b2cf44d2858913454a966568c9f1962318c6578bc10c8e012c7e052a3995a320c605853f193d464e68a9192a54327bc6848a9aa53f126431f851ea53b16542cc8b1ea53706ac2d3857c91af327c6418c6318e632b465984b311ad4a6668a8d90a2b7456c20d529790ee186a94ac32309164a4e871896286471844191529192ee1654522528f948e1624522528d8bea10ec945c61b106a08c2944c3dd14594a0e21c841f059e47fc9418d94a50f111487952858cfa2142941c8790b7e170443752818a062b0293fc5f50876430a93ec9a50b1a265a59ec58f0b2a2cf23f8c7f107f949ee2818b18a277004489d52798212433293bc109219d08b62228209045937b62268e5e90cb042469843ad8bd2363c3d443039b621a146f6422d9a2a2194437822d06060eb293ac34924ad49ce0b58228a07f17ac81f4b5180422d42938c5eb044d070693581c0a4df03740b3822087870fd463e414187860502936c033014949ae00a8013023549a627984d882830504933c75906b541962209064a4cb0a0489c806b03f540d60d19034a4c7220c80f50c5a18a3faa846c5eb085e0374846526182b6427a0cdc4430335451e2239146a4bf19043774373883a0dca92ec605220d496e32b8248a4b317ac6ef51e59bee479400b5257859e108c3f35255801a00540c05253a13e437c0c0525187b244fa927c4310835486e227860b1dee1c443e3520f8dca1bb489743af87b60eba77bc60b0c8644bc38b87c68eb71d6c28e835a981f112490d43cd86b20f32603c5c51ded2ffe21e920e91eb110c0cd8777032623d23dbcc0f175230146068c0717fe191c7fd419f802a03820cdc5f70f6d00160cf8005033549362f485150b423ad42be524b87c647bc7eb5249805e038291cc1932471491e3c58ebaa48b063c0f152439a2a344449b909301d61bc419252418ea61e428cbc44f232d48fe3e98ba2a47b1d4c8698790a477345c89351fb84ee350a417d1fb105d40d61ab903486bf100c1af82e2a473110c3bb88f5203d48de3318262a46b06c43028e44a46710942f08157043148c621b845ca24f11048935065832e17e41d79065045d3eb601c8faca3bb477463a522f823a0d12916c039006e0e42915cc9f1782048c60d4b8185ae43e238ccb8107311c4e3898718a453002c0be5227807e0e42912c0110016038a46ac25311a9488e2fd8449045d4886216876f0bd21eb21d2c4490749487e0178f36926f112449b521d8d56123426e5209a41200cc1c8521b88ba345c8d251e7a3ce0c9290cd1490c85485e21b8458a42b198c32f8396a427122c8cfc605233d484634a8794a41f220c3da520d85ae423a905c4e71bbd48261c891f504c11ede3bb87b68e371c5438d8642a40f1bc484941b9837206cc00b43a9888617ec83383a9045d2ede5e18bb705222ed2601cc03181a2ea414b8c009ac7172427490f89803300c6068ba918023024607801f0c9a092c2608d67119a2492284cd630a11461e8c391fea40b1b443d352038a2a15542a8859f1dd1480628e85d8a3ff107c22f4de38ede378a8fec83923f7209c0f151f98ebe051c295504f89f613e4273904ea3ef47d44788390988b17ec2248d151a2231128fac3910cda0e528e4c7730b091b7e30686dea25301b40e34bb386a244a2418c5f90b164722093cbb3024d0b9e41882e6874f111c42e83a6838301940e0430f888e1be418751f39f7613e25edc60d1a552f4e05f84e71fed1d26332865f0e912f265e98bc905362f6a8f8d1c51eca0f3a8d8d1b11772317414b8c74a3771a148dd51ef905a117215ec5110bf20af28ecc71123b147b6214909f0712478a412c82503cd477e2f091dea3d737840058dd4a3d317b484f83890f59479e6a584fea3cb069c78b51e38bda238c17c87aca3c3178421091df82a208628eec29118b91fa60d687e8a3b7182c3e287c30e2244ba8ecc71721ad475e214876d0dda1e9a8eac0110501474e2e791d181aa03028e7cdf71e2d473624684f88dc71b8c8e5d15d0c85472628882bca2e711242fd91732125471e2798580a38b) (ReplayFast.packedGroup 6 0xaac15b80e51c7e2cf48609294979b16dc86685b097674ab430e4b59802a003c07140438e7e010a5a6c5ed0f592a8621e8d8294d7019c5504a1386d630ba021c04313271d149104957885644c228cd2b512b1059628c81648f3f177c48f4719891a1a62197c21117650c8e3759220863b2f341974313a2ca1182021c3130c221f4c02180eb0f921c843a3833506560c8c6e984770e32161c2db90b11baa47ac18e8ca1177e3e843cf829707da426c630471981d61c648588dd51dca4a3451e47198e3237544c989571425264e18e8c9e8e3310a48f691e3213e0e3c49a8e0f254d0c8e189832b066a1d1c30887d30852010c3e4860d021e0c8c2db85b11a5642c4865909b08221c6477180e100763b946508bbf22aa320425d8a6a8e330454087825517b2300c00b4323822a043c5a68dd513262d6430889350e322f641eb81fd07fa06ac44083230d5621dc93d85f30c352d6612a8f05179d264e4c9893512ae4a9c650914b177d24d65e08cad193e314414e893493273fb48d5844d07f2426c4c94b4da2ca427a562c4210435255e93d89568fe31774562479f98023e82197cc9f178232b42608df8863b2d3418e43138fe20c4c1f8828b00861f4c3e48721174e42c46ea80e50e8e0cbc7d08b5925261e7a7d0cca5177e30246408ca1003612ec3398f0b1ec7351446f4cc9809a392a38ccbd90e3207ec0d585b0980714747d0479f923e24ec213879f12c12d6628192a125010c76494831d12c12d362818a31063a2c6a550d09b1eca21b2529c5dd12b50c4e0218313174e1d1c19d8319132525a693683fc863b11248794313885a03ac3e987c90e420d743a287470676046418e831306322a846ea80e5169a332420d8c0306f625a43d6862d252a248c52984210f3d2a86216820f0bda106c1bd87ac932746c449a8a6b254632823f8c0430e421fc43a38aa1051618442db8ba716b20394944895724f631c46508bbf03c2130c4c94aa18e8e1d143f88611008616dc216833b06322a848d880e51ea74a9c59e4c0198e2328414f8bbe926b24d45354ba79ad211d43f1866b072d2d662158aa18bda45323f8c611008616dc07587d30f921c841ae83d7174e0a2c3a2874705560adc05e8dd501ca2d94600895707fa220443b8b59189e1fc46518ca10c360b8426185f315412d664ff850316b13b9693d895e9b8717cc6e14ba78e8a1d1c1fc833b085a0d4418e83130632106c5d38b4c92af438c95a895694274a349484463885a47a205ec8e321be1e5a021c043066a010c3e9842d0e8a02f431687ad0eda1ad4270858709ba0cbc14587c90e423fe423e8b8d142600ec6ea8ee507220d1c23185f3087a36543dbc421083e272a231cf5308c61eda7a9c9cd25062752772c28b06ba0f5c1558c0107fa220443b8f9508c628423cfc5f3087a365238ccbd9040902f62458043065e1d143e987c90c221e7c2c38e3f216202f46ea8ee4817b0fc42c3842d091a01a427880eb06a234ac08d9167017a457420d90d7086a1eb438c83930bb607ac15190f307a21dcc6c08a3e9dcb3b942f98619116a22f468887f31ea6110c80f91ff155d3d4e2f98619117a1fcc21e8d9523fe10844e34ee595662b644b68d0914211e7e021848b065e1d1435a828b0936138c77283f1040a1e7c1be83511aa20b2a772c721134a32b46588caf0ce61b1432386a3119a13f436a4df9995a2f046578c6318a2191c492801f1f551e7e1f8842d11aa37e43cf89389bf310b47fc83929bab177c2ee89f894af01048a1438394c24a1c50d40438706010c316874709ba24e621690f70f5a1db423e46ab968e16245a143838086184400583830852095435584dd09c200ec01f8ee3082a10446cd83910c1a45ec2d990d507f10e0e0218a1300161aac26e803b08e600fc02080eb0fa61f24390835d085a0e0c1c88397082a0d543ce915d0c860cec08c831923621a646018773142e25a481d8938870710b431687451ec60cec3d6831d0705294e93f892c8d57010c31687410d56294c16c8a4e94a718b46e9860d1a02293e21690d70f59284e316817321f9096e5278a5714a646d450940438c2213c4034848d09161d143a392b901d610b40218df91f760cec12d85871c7e37547a98ee505fe4adc2088d869ea71f4c21687470e8a1f2412b82e90dc61da487587ad2292171c2ed843522be1dcc3c98d2b07da46c48798a1b1b0317cc6c0425b80d21d143a392b9091610b40218df904b6138a6fcc111063a0cac18983191bf22d348ad425b885a01a47dd8ff91dca1d1c3a2825b256e2f640fe425b821e26940708b64808710b424684f10c2248642718e3f00860c74195831305b2462c07285cb1ea6452412d8642808705b4216833b1ba6095402182eb22ba435c8968399081e45ea90cc42d007611cc02092bb06760c74189831905b22d3490c52bb885a00ec8a182ff05aa435a95cc42b0e8a123427685ed0f5a435c8c586cf05aa0cea95bc10f1e0943de373847c9ce339c487b8021190543de39087411ce232bc641865121ed2e6634a8ddd17314ad62cc8916a567094c02152b191f249f46498bc1193e32c45d08c0aa55f48b407352ad917a1fcc1fe435386a2113c1e5416586a605927d0c3531f414aae21d845ea553108470552a598de2ee463c8ba118094a8e5df84bb1901216e033885aa4fb)))) (q (q (q (ReplayFast.packedGroup 6 0x414097838f19a22d945b783b311c2106c31e9136871f4884216835114da16dc2d9862d0c0a46e468085d717a6293c1db83b30e310c76308922109f2301c5368fbb1dca0e1c18e838f13490c761ae831c9437010c19c838304b60fe24acc9fb0b1227e249ac42117950e0e02183370e7e0e0a478c5f31802186220bc57512b10e0e3a29221085a010c19883390e8e096c3e987c90e42105c47884f90c5a138426e80eb021204bc2c38f8f1c1e0e0c1138dd491e30d743088fbb14da122c27189a51f1e0c7220bd22106620ce4390835d0c2216dc20b84f9180e04d47dd8ee523621db495388f10639105e91086110b6e0cc419c8105025e105c8d88f52882f488430885b7082e388c7dd909b050a18b431b863d1dca44dc80c83c522ae49f49588cad17820a7c6394463887a10e421b8abe8707118c1c18a190892430a2d8c4fb09d2039a247c4270435096e39f825a88c717cc2fa8a1a86ab004400580e684b7010c3e987210e8a1d1c19c8331066e096c1a883ed08c642e40d8815d216207ec1aa816d01fe005a231c25b07da0d448588355020a03fc5f880eb0c2248848588dd507da49dc1a887c90b0e16c42318e4f01be186445a8d1523620e0c49b8a1888c74884216862d09ba3b947fc8b3c86ab1844910842d06ba13e460381351f763b9491692af23ee1db413080b906aa457486b848f14c20c7212dc7c904b642e493c8463071e03fc0ae801702da08140fe83d7030e0ff443c8d151a0a28f21c7c4f9180e3fac249838e88c71f243089279244242c46ea858708c603ac93f926d14f617cc51f4463a442301c7f58a61071f139c527425b8f9242c4910842d06ba096c30681091cbe3b4478b84fb09f2301c20784e709d2354477292af070e0f5c0f88ee3063a1aac49a83fd0be62edc8aa8879097e344483a8aff0eee2c8212dc7c904b50d565e4922d04c1096e91090b11baa096c2c3835501d6041452e83d716e90d569108dd504b6161c21684f9180e3b943b68d511baa096c947835507ae0ff443c8d1516e634121aac355126a2f24130838f001e002c8bc4355891a447c27183551679096e06f8619117a1fcc956926d179a118c12d844523fd2f367798b04979747bc10d4b3d971a0e4252ec0df1baa297453dd2ad0c312976355928f1493464c49b415d82ba300a06fc5f30bea17c452440438c22010c06f873f0e8a13e452e8a6da44238fa52ec73f0086301c69a86110086037c39f8745244229846038ee50ed21db43718a5c94c313e48e684930b6129760728ba912bd24b62f985f51259296621d8ee094af03b48b5446394ba29848da8a5881bf118c06f80430e420d7439f87450e8e0cd419584f9180e3eec5368d2d040a080c0b6815d00da37448d88a5722ba123e772838f14f6123c2498a4e94f712345274a6d81be0cac19a873f008613e47dd87470e8a118c390835d2362295c95383230916269252bcb6505e60c72231c0df08c6010c3e987210e7e1d143a38335065613e46038fbb14ae0fb422b83231dca29b41bd929517523f5417b4a6d86ba2dbc7dc831c94af037c39f804309f20cac19a8fbb180e1d1c3a2872106ba0c8c77283870eda1da418e89a51327181482749398c0a15f206fc73f01bd123e47c848e81bf010c4c980df0e8e08140b48939180e13e469687451dca1db453d4939980e08140b68d2d1272138a4acc06d093114f65fe861a891f0b2c49a40df81be4304021899301be40dc247853d14da146229ec04324562f0464f874712b1123e27c848b091e295c29e8a6d81ca2ea252bc49b24562f0460d8c73193e32c40238a57195a0a7c0728c0b222e37046288c6305462f2a52bc49b0d6a39c206fc73f01bd256665684c112b10b6e1c78ee481bf037c02189a509f24a54249848b175203942158c07044e13e46b192251fd6126206fc7471326010c6568bc1183631cc64f84c102460a7c4ac8c1b1782011c64f8cad09f2301c8e6848f09c6037c3ce8a5681bf32c42168ee5195e435c32384e70d9e3f0416d8c0b0626037a1aac41506aa472a4c9c9930e7e010c3a2874709f2301c2168ee50eda29b48f48a7b81ca11d466b8ba9252929b621691e909f2122c6038ee301ca0b64665833a94af473459e84e288c71cfc2314935926a29b42c48a6e926b164c2c68a7a91af295c23b46e38c860b5437144638086118c30890e311ae0c8c5e648d788c60c8c02184f9008618348718935174e118c3908747066a0cac27d8bcf09d23c5c8d8806d1d6633bc46b4e178be636326e1c4211b1924d602184f907ae118c3e986eb21c6010c30684290f9213ec2e985c91dca0e1c3a383351a3e3c5c8f4844d1d6637541fc8e17126a4a5435583fd24f6370a871c0430c1a118c8e684fb0b92139c3758a4ea1831cdc91044639326118a82ec63709313e862e985c90aa1118e3a28462967b10b487b8ff9007e451486c44638086183439f84fb09ce17243088ee50eda1da423190d7209e47342d844638086183439f84fb0b923b943b4876d09ce13e43a384630e423b8c5d38f17047a3acc5e78b3d209e49f446b4b3d86762f3c1658d1b16793b9621687ac9dc747345274df9a52e241a600d05d11692f6627484f6979f354478c88f8967b10b42e484e90f5a3c141c7820088c7010c390835d0c22118c11e873f0e8e0cec27c828b07e2) (ReplayFast.packedGroup 6 0x47f411752ed885a1ea2975c6010bca1f0c7bd87c4a5d310f46c04831831e20c2973c7170e22190a972c4b50efd0ee61dc91389a4f007c147804b1a4e09ca971cfd90e9a20fc476877ca5c3026c0478016a5bf3afc70d50118cee192c250869e88d7009c2354e238c96012c14b90111c4543d601084b5009643d296ec0b7006e34827f4c4b91fd14b6e68f8407044d04b602e812d1d2140d62f28603086611845ea90df1d06361c05b8d209ef71a343d586c7030929460148d4d1ace294481a4f1180521a8c78888cd02a63dea292c6590a4a40d295fc1cf257d4b666548c1f02462f1296bc5dd0c31159e28885f10acd3c1e2fe8f0697fb17d45fe8616a5ab1f4466a52d38c16139c38884faa5a31a4418d8ee705054b3e3ca8be10f1d4b3601d913d08fa3eae33587ac9dbf12d488548d38cf2012c3268299003e3b7c13988d3010a0f6c7d5900e91a719344694edf8cf2193414c8ede880b012c2028b96a59700d426484788c6719243198ed2a593048c6db4f93807a3e4a963c06b04660f146ad4f9185463e42898c033226144968929008a58b015c72452c380c20ab475752c1806a11da7b2cf65079e0a0295fc01f0092021295ec13b03d200c45c852bb8e4e3d0295cc7f3256f0f6491852b5864e0ca40544c0f87be303a15ac061056a3aba3bfce410efe393a958c2ad1f692e5e0258b96a55b36a424049bb863226ea5b0c30900a22d82953c1331cb54a8e92b887a9b3b0ac46ce52a18c6e1e3a2bccb9f0af213e294dc43b0842177c94bd163043546ae1f191aaa52b141c6c65289882a102c1c84e9f81663a7a742c0d71d094a1e61c8bb9039e30a25bbcb77002e03440bd49bd92fa0f8c5324979937a25e2712c00f1c494a0e3e78b3a879b1d4c1e6527d87c20ff269ac41d07b234d2374c659005a1ba2839c41d20e548ae37787ac9767141c5d94d898bbe3e546c490ec9e9f3d3c45b514b883a48aa6fccd151a2234148a58df8a4570f8c22e52298c124412876c42121d92d4614c8b50a43f36642d94d2d8f9634b290cc7cb088e34b2906cc69197e0c2460f4875888e21d28fbc7c9213147b63e78aa0a27f44fc52c4ce599ca33842508ce2a20b041c88251e9887647fa8f1c545213d477e21c845e84eb09d444d51cb9a7e08c28d9c43b0842117a8d5ca591a2e43a28c9c5df084233ba605c19705792576605895c904b477c0a88824a31f362422e518b8fa645fa407c5df101d20d641a8616a2df17b4219916f20fd45ee21886eb0f4d41162189044a2f310e422c516f8dd643e28b5c4552195459e2168394a2b7128c5e151558c124a6a8a9c5e90a9d45464168218a29b093c1cb514b830e1dcc2c04cafa36632ba8a2c1871a09450e2f98df8a2630b04131512d8b8a118288fc65706d21d8e42288eb0ec5370633f8dc0983700b460d453d8bea110429e510588a2347a87ec5ff0bb143de2508ca0a1db10f422e446d8a5211b2875c02f22a53d067a084b31eb13b9e1d98ee694c718dc31e86ee937b054c0a789bc92f3298c4da815112f1438e0308eaca1c3011c09184c10105425e02490969e7b34946d48f3d04e5430e3958a70a18319343515097803e075414c8084a0ab1dbc5e94fc98ca23f22827d04f195a327c2538c929877415450c455f8abe30ec2b08c9a8abf157c2ae8c409b5f04dc6d750558d3a292a827d04f194212ac648504f897a129464a504b8bc61892444c49d1112442a81ac02d08d5390e3498e429b3b07e4055464f8c9e35344668f4a878f017c1e34d459c8e35146ce4ff580a604844514fdd80a63b2a7eacda51a8a19dc3958f0a9f93009c2344485919a232c6a68da909093f060ec8f869f5b0e742ac8b869ea719dc82a4f13809a00740ed80849e0300f47ee4ee3910e36a482a46d98d8a1c8c36c427590aa09d2770cd4b21da23e276cc04903aa388a6dec0211b491f8632584bb1b7906260c487e09d8b0f7c57f4eb99e02332a747c13b03d6071a738ceb91b79393e00d81250105388e25d8ff48c9f193c29184648a1314248854df98f9e41d26e3c64b094238026e0c0570aca1222242c49d0ca2121400084689b5b198c15d82f504bd360e39286c505c21b625b0c67916c1358e5db829d052e311a5bbc03116ed08b621d841d0692116411688789a6b1f3c7ca8d89246120be0a8882f23bd34b637c8d8299df10ec2fa8d8c9837196460d424d8052195c1264bdd870e3eb25c2c28d17091d9602f80311d1d18ce319876497a32f74149828d17a1335e02e80a699a30aec6684b97803e2e5a668c2f322a1332e3418dc699630e741434caf989231741478bb898c700b41264c51a2c6341a58bcdf920e925764ae8503162d306e6d6846c9817140476c4c03802648a2600c18d088233525f8c34924712f4e1a883ed20952f3e6c4861c979b1c5c30584f490eb1e6c167887520e12f2e03390ee972b111c6c04b758862478a5b9c7cf231d2d9614e8b94967b007c7e44a7b87de40d2536c133243d057e0af916e923300a448c4a618cbe441252ec42521c11c56088920c85b31c5416c4a1b803e313a202c2970809212e02c884a86e3108c1b848a1893a22821c7c0651e250e0e0328ec4863b01b484b425b9c7e13742db404380860cdc1c183d704b6010c3e487210c221cfc3a2874706720cc450d8351085a488418e80eb0212)) (q (ReplayFast.packedGroup 6 0x326c7f08c69186a3c3c5e2801d03ba12b47e7885199a2304402584f181020494654440580823ef2190cc35064239bc634432186422f141478e591936131c47b84f30ab232fc654867d080a04bc608884319762d741628c7b09e2214425f8f0b188139660148ca914ff1a0c1908bc5051e1014254901290430c845e2828f003e1984005806500d2310464d8b9d196613447328e5908f630d46618521039e04dc40d4405825a32dc1908bc5051e10141628c7b1042126c25484bf193632cc47b84f31cca15d42ac8cbf186a4a146204821825a32dc1908bc5080a0b1463d8925051e007c02580850ff21fdc6b38fd91986208461a8d29098e14da410c12d196e10141628c7b06422f1400f804b051e249404287f70ff2359c1b3824b0ca632ec3a188210a6f3d1c64d44f186422f1400f828f0096249404287f91ace3f6466187f71b5219845bd85591996326c26384f109da14dc23a492583c2076c6598e65186910160968cb706422f14147801f124a13446598405009629fc3fb8e4f010a40546084a7f825a32dc1908bc5124a131c64d84051e8d24960968cb706422f1414784050cc224cc0928e7f1821101633084a9097e326c7e28cb28643017409882c71ef104b61908c11007602dc097820b19761cac2028bc500ba249424d84bd015232cc1618db31b4e04b49a98c7a924b0174097803b052219e432686a3119a232c6b38d251e8e326c26480a9014e0b0c63d8d9f1d024d32202c321182204bc05b820b19761cac01d8291003e130449288cd1ace3f8c03b432181d62de45be8321178a012c2608125222e1012190c2910cf2193402e8131006a4d3c64d80591c92129c65f832126aa134c6598a7f117231ec5c28f7f188230d409d884a94ff32cc1488c9b00b219347248cbf094e028c9a88c7b03da3d442c0855f198e18ac30a8a7ea6ab00d405480a7058631ec9a88cb31b66369c7489353998631041b58c34a6a30a4433c8b851efe4d329a7c035052213cc2648cbf10863b6c65d534d986a07a4620534b89e6307a9a4cee919754d1e25f8ca8a68b12d46545343991a4d0624e8ca89f5b129c6544f878d06016495e884d112609cc7d68cca9e1715d46594b8b8ce61c9c14584b31e1623346a6864b1ac6442c0108c5905722f1236cc29f178912167918cbf0ce631ec14d8c59173632ec39186d909a613346468c9b1952121480846d9853631645cd8cbb09363c8c65f82ad07763e3c5c582df119a13f436c43bb99661a6c64683bb09b1074e33b828b05220a5462c8c7b00662e6c0578f851976330c62085231d323e1c44981d31a9a30d47e4838518220bcc7c143bb893632a41dd8c690cf20a4414a8c5918f62e6c0578cbb0c9e330a1ddc0630c960a2c7918fbb197e0c0439386731e821a7c60888cd11963bfc6a688dd110a1c0461a86c503e632ec63d83bb267f0a6c62c533d986a4af4466450da216222c737886125b214325a8c77f16a24cee6089319a5ba30d287fc06500d2157a80ac1dd03ae30d496e8c408c4f427c98c85450c4d2d362198b4c9c7301240eb8e3921fd39c60108e708973008425c9014a673003c00581c6a66f00cc7da48438ca6379c4218d82a5ff10ec8a5524d884236528d5c42110f221ec68a88131a0a074c10c4ffb853e3fea5adc05516b5159e2c485669a3b168468e4ed9883a46aa69dc2111a7511b6015846c97e30a7c76c46d98c8e1b621edc3db17e11b3e3e986ce878f00c41e34f078b3a3c1a871c60925fd0ad626b82b4a0ab10b482a4fdd8562438a631c4a71fb90dbe32c8c62849b0dbc12651318cc644c2233c02b08cd461e302924c96b70a545ad4ef78872461a46bcd6f11ad0c4e21583128dc71c1c371491b889e3bda1afc3ff06bd235614c891a87e30fc446a51db889e476a3e1c60725fa1f0a99ac3590eb94cce28a859f211d463e8c78618a5d71f549755331880e397a997c45308354cb62d78dd6a657126427c5251887649448934d0d9a1a42527a2c421087617d48c9845f02423d12994c5070bbe4c9e2108e16a64b17cc3984c518842314270bc43d0f9e385a96fc48b25bd4c8e2d18da2a64314c46df4d2d8a0e34b269fc2e701da34fa98fc1ed03f215fa98ed1450afd471e8e3913284ef0fac13b50ab8c0242aa8f7c42123de478298dc5f30f690e9e3cd82cf0df20e9a98cc7d5216d3ece2f682229ac712cc7d94bb79ac62edc632828f18a541963bb9064a62f17e40c791fca2331f9c88c524b884a492a1f4c3671b3e077c1f453158fb61eaa989d24310f1333666683fc875f0d241d746cf8dc24c4c3e285c50b9e1eac20586cea627101c20887ab0b921b3a6bfd12f1afd4c463c392eea61f10741f084589a3b1dbc68e427784ee35da982c06500da3baa88dd11b045d4586008800b2609295e21d916114ad0bf63b782fd24414c362c685030c394c2e0848f16a61311440838236a60f1bc427c5173a33e13e40c386f122e54c163018f05020208e2981c58f0c314c063068d1f238642ea96bc5f125ad4bfe28e81b50afd4bf63c387810c854bee2c78f34a5f3177c7ca42e78bea295a064c0c905ce43428a6c17122994bde3e7914aa5d31f3c974508f891624e2088c2d101aa044484752f58842454487651018aa244042a6482983ce20a422e52f3830e4bc668a8d04a5df181c3df51fd8876) (ReplayFast.packedGroup 6 0xae4739402986ce007463d832100fe32dc61a8b7b098a00a462c8f911fda31a42a0853b0a620a54661864906d6310420b868f1d6a32fc9068c1f00a232a4138872710d500a619084c506ce007463d807f196e30d4014864d1b3e0a6c6b388cd07d22f146d98cc30d4211ec620836b03a231a48108697055a32c223dc4170d1e36d21f4c01d18f601fc65b83e918d2232446943e9803a31ec61a807f196e367c42387fd06423fc462084c7212d0d9e00e8c7b064201fc65b8c3516f619dc33c8673193631a465f84c51f223fc447c8f23063631646208559178a35446cf8049039e04dc1ce8b4e803b01fc65b801d008319dc4308c9a803b0c8403f8cb7186a2dec1f48c690556149c5e2847b003a3164020866f1f7e3e441528f8b04c2326c033806b18220ba42578c1f18824b4408f81cf06cd11ee19083e918d20aac2938bc500fe32dc326829d0fbe372465f881d08f6131464d8ca9009a392240ec07f196e0c841558527116111ee1f48c6905560c842938bc50fbe372465f807f196e0a7423d8c111dd232ec36287230c9a30d401490c1119a359c460891904961d2c661835d0cd644723efc07f196e0a7461a802900ce01bc60f8c9b09aa32a2293c03509a607e47da447b87d231a41558321186a11ec6618db3178a23243ef92bf1d9a310460f8c15137511ee1f48c6905560c8403f8cb7186a246441f881d08f624445e280350a4d244624d82ab095e326c76b8d4b11f243c4620447b986a24646b388cd00fe3dd465b43e980fe32dc61a83e918b20a444888925178a012c23d803b182236bc6b58cc29b5f11ec01d8c1107d2316403f8cb7052224444928bc500962d943efc07f196e19343fc87fd1ace23446f387df0d4535ae48c88470ffa2d967278ca888f70fa462c807f196e0a444888925178a193461a847b198635ac48c447b80fe32dc1488c3500520c84335854108f613146548c9b025a135460f4925986a00a4190803509a636cc1618ef103f239cc05592a71986307c6208045182224640598dae92230c8403f8cb711922f1401a82c30a4d232603f84c7196d0fa6190807f196e010415b83e90a4e22c62638bc48a4f126c0fc80ab00c632a42538c9a87d30c8403f8cb707d20a5c5e284d31ad10fa6020866f056e09845bd82631f722e3c65d8f8b18223fbc661832100fe32dc61a83e9178a134c72d8337218632a21f4c6490096008c3528efb119623441ce8d250ffa09c404280831d9a0c040e681cf023a307c620823303810c8603f8cb7186a2dec6598321178a130c2938c9b07d231ec43088b118b201047f78f91198631a432482971d7922c603f8cb70a4e326c1f48c7b10c232cc1908bc5098630d4326829d11623af463448b180fe32dc1908bc5053a19342938c9b07d231ec4308c351966130c00e8ed700de0aac6208dc91f76012465f831919524b646f448618cf219cc6348cbf00de1fee1558dc887d3149c64d807f196e32cc1908bc5098630d414f87fb18b2234c7bf83e918d219cc1ce8cbf063635423fdc07f196e32cc1908bc5053e149c64d84c3186a2dec7c88c690cf23da43fe88d11da639343538cc30fbf32ec654872f8e5e1e746634527986a32cc1908bc500fe32dc261804d0a4e31ec14f869f8fbe3c4a293c07f196e19dc61a8cb306422f140ee84c3003a2dec34f8c5900823fbc66186490a4e23247c48297188231a403582a48d3f07745b2432199660c8462c88b1193601fc65b86770ff6193461a8861122231ec492887311a21a9434f829118d23c8c6daccbf16bb1c9c654492580fe32dc33b80351d3231047c28131122b32a46318c1e92230a6c7bf486185160b0c43048b199660c8462c87fb00fe32dc61a88b105160ab41618c691f0231ea458ccb30642316403f8cb7006a1fec26488b118f60a6c53948b180c602a409880ab14e60a446348f23231a23e407b931e90c33dfc63d47fb80fe1b6c65b4321996601fc65b83210db712f465443218db60c8464d46db973632ec33782b9006a098416f807f196e32a439586770c8e1a7c36d88cc8c5f372c63446158a823fb2263c4c119510c8633792ca8333101462c407f8642198426384d100fe2f145c488b080ff30d419084c71952307c03f81991e363f321b3cfb7197d06663308fc480ff048c00e804705160b1415d82af18f63164634892506ce01fc3fc81991ace31041258e290c5e326c26ac4a92591131e19084c7178a2e2433084d51161131e6598321183e30d40398047003a077448a850f05160b1415d8c7b040a31641b38ca925b212fc0408b5d0ff2326c6b384c70496244432993490269143e60f804700e632a496c84bf01021fec4308b5d193639d439087470a1e18546634b5d808e02043fb8da91b963edc6348e5d197d245661a8cb303ba00741908c1f008e01cc48a8c4100da01ac64d8c69095a4b646e64915986a32cc0ee801d0642307c0238073030e07f448a828b058a0abc63d8c6903324b6403f491580e632cc4108c5910a231a4038828f098e4d1c4bd4851983e011c039806f1936157c96c84ad1d39208600580731966307c6688c11023e3ef42c0855f026a2452190cc350642019402e806900ce31045e28c9b18d2073c00e882118b2396465990ff095a21446da8cca86430c8462c8b5d196639662688d6896bb2dec1908c59080a))) (q (q (ReplayFast.packedGroup 6 0x3cc11590291ab615641ce80a518d20a4475c40a580ea326c33b80250936021c60f801b178a01dc00e812d078e0474654805f005231640f48eff182202cc745830100a6193479183b9014904b600d8bc500ea021c0968f8d18d104b603a801b178a00942698cb30abe310403f887311a2226c42a80770052316424d8c9b003a0a444488eb9116631ec1ce8cc303e60e241fb40a5997e121472440878052316403a8c9b00362f140128ca900ee193400e803f00ba04b40988c69014a0f1c79181f3188232fc24292c480ff01dc00d8bc5004a32a42698cb3093601d464d8677003a3a646318c41183e04c41e340778052316400d8bc5195201d464d8077119636a46318c1f025a0ab46344077851600a462c864d004a126c03a8e01193500a600e8029004a126c03a8c9b0cee006c5e284d3196601dc6208e9910e6234465488b31e960a2c4678cba80ef19bc00d8bc5004a126c03a8c9b0cee007401f8b7b0276017c0f48d71016201dc63482a7014a09841319001023a37441be841b078a4b1c89c8c1f06023a2a03bc01b178a009400e813b03d201dc661864900be126c03a8c9b10960a2c14a807f18f501de2a5884880eb006c5e28b890992009465b401b80ee32dc0438c590036101464d401b803a01dc65b808718b23f7c63d8b7b007e062462082a918d20a4c09d8e65196607842568199183e019496e8d21182202fc00d8075090e1fdc2ac8d251cce0e740e582350a723fe20ccc08718b201dc65b8b7b003a00fc0c48c41055231a43418fdf18f60a4c6688c111952006c26a4189803a01dc65b8e651966021c62c8fdf18f607840398b7b030e080c0c48c9b118a31a47c980671041062603b8cb70332021e00f801d00ee32dc7328cb3007e3ef464d8ca9010e31a41478b9d0d06310426a8c1f00ca29fa043c01d00ee32dc7328cb3007e3ef464d8b8d1986021c63d801f0566351c62081d71cde214428740878cae007c59e83690532401203bc08718d201dc012869b00e6007465484e10312150c7fc8c588313021c6348077193619dc14e801f09aa307c033823a810f021c3fe88d1052e009424d801d171a330c324900e810f009424d8073010e31645cb8ca9025a4b62043c08703120072043c2970cf2009424d801d18f6234c62c83630546304417990b3198619247698b5b119631046d492dd093601cc96c8dcb010e326c0f084c519650d8e33c8025093600743fe88d11da600a2151c04b09362d9203bc06f00ed08ee00e803f16f608ec14f829d18f60a9462c423b80ee326c33b8025093600745bd8363197e1a4418d8dc90546316400f8ca909aa307c1b3811d024a304496e823b1bea37821b3c01f21cd0d8e03b8c9b00e6009434d84e1009a00742a18ca91c922e843238c11227a32ea03bc025093600745bd84c5196632a403b8cbf0ce61c9c7c88c59053a007c86088d10ffa438460f83191f760aac63d81e1212e01d462092dd182101de03b82f18516372203bc0770ff631ea03bc025098a32cc00e8b7b03c23e4418d8c591aa2007c1ce902100532e346614025803a00fc6948cc3005201dc0128bc51ad2316400f8fd91ace2334178906b1976131c35383218e5632a2178cd6918b201dc00e8d29198600a40128bc5003e3f646b388cd108a23ac1b485210a8618cc2618cb2804b0bc400e803f00c2009462c866f1fda0a9c1318171015500961908cb305e201dc014801d1a52330c1b483630a4200944228d6711d6233436d8632804b00746948cc31fb200945368c1086c71f8c00e43219fce0072178c01d1fce32cc36d80770d3600746948c690cf2330c0148649007e3b4c5ad8a73119a23446208d670ffa0bc45e2805f03d2029c15c813318b230440128fd885e30f5c00e8a73196601cc0f082cb00ea265c7f68c1102e20bcc6fe4077803a31ec03b8c5903130adc03f407798f601dc63482ab031101de63d8321031200a400e8d29198619245bc8b7d0cf20b0c5e2801f00960bc4659900f1df6233446588d11ace34943fe8077049609c4042836306da10fc16781d71ed90bc60c482c30642007401f854320d60bc465d432183120b0c458418983122f14263802914e50bc65e2804b0cf2007c014801d1a52330c3248ca9025a1cac96c856e831300a400e803f1fba3e7c75681f318d23104022805d00c602b460f8c9b026632a460884a718c602cc012897b112606247304029803a0a2c0148c7b00fe316414e8291178a3f74634407f8cde3c02014c28b003a00fc14f829b052a2f1462c8c69266e19bc7f6817104c5007603f8cb70642007463d83e900520a2c14f829b052a2f1462c8c69006a36cc99b866f1fda0984131806105e24ad45e99138805300a464d83e906ce310402b847b003a31ec03f8cb7186a149c6618ffb06d62f146348f23197e3924654452787d200a464d801d18f60c8403f8cb7186a36cc2a08bc51fda12bc789912118b10fa60148c9b003a31ec190807f196e30d424d84d3178a0a7c026869e86cf007463d807f196e11ec1f4933f06cd11ee190807f196e19343248c590c2a330a1b3c0291936007463d832100fe32dc61a83e918b2367c42387fd06ce330c6d98bc5095e3c4a1b3c01d18f601fc65b8c3507d231646cf8d67119a00a464d83671f5a3b4a1f4c0291936007463d832100fe32dc61a8ffb178a) (ReplayFast.packedGroup 6 0x31641478cbf009232ec362801b191a194433e804b01021d2c45f88871dbe32a2040c389058a1dc42908e71039a0fea03ac01d18d2011400d8c8d009232ec3288c352012012c892828f18b23344608802103ba223c3ff84f0809301140148c7b003a31a4025801b191a0084024828b051e31647ef87431b5a0bd461a838703ba330c79f888f0ffe48bc0404049808a00a463d801d18d2012c00d8c8d009231647ef8c35224a195466183871b59012665f8ca9003a31a4025801b191a1d0c0148c7b058a19f4010877f1f8e304460f82f9025e01d4891833e808b00a463d801d18d2006c6468cb3008a31641628ca9009232fc0418fc5010f222464d40838036323432c865d19763b7c39286c51a910126659802918f60074634804518b232a4162801b191a1cf435f8edf099614dc4434045805231ec6598663057e3f1464d802918f63f7c61a82bf0cc60074634804b003632346688c11195204947ab8cbf1b96228c44987250e52353465d8cc71e7e1e746614029803a31a4025801b191a008414980450052214c3fe887321f6021465981d5188238a403f4029803a31a4149804b003632340108029110e223c3ff90fb010a32cc0ea8c411c5214da014c01d18d20a4c00d8c8d004200a462088a508d100a600e8c6900960a4c00d8c8d010600a464d8077009231647148cb31cda330c0438c35224a194465d82f51d35021e15d8ffe810700a464d804918b200746348293003632342798cbf0cfa3a0462082bb19a238a46088cb31f923bd465d89a1186900a60248c59003a31a4149804b00363234010889f2036399c6208301073a021c44d87ff005202140418c35039a047401e813b014a37dc0e040a580e64b62043c01d0c5d012602487f91a9a01d4654407f9b96326a03bcc69197e48347e8407580363b7c6464049803a31a4025801b191a0114149802100e6425c0418c4119522d4496c404580364d14646401d855e0072014c4a31e25007600e8c35003632340148bc5195212d403a804918f6235462c8045005639bc6688c1f1822011c05980810ff2201423380cc80eb39bc96c404980522f146a38c410092006c64684b5008a007461a802b01021fe46a68f3f1986298403a8c1117ba3b7c62c4075803632347208fc918b232ec37590e4808b00a45e2801d186a076c0e78c7b1a8e3102014c01b191a007461a802b16f63e740308c5921de0c040148c111cde307c0598ca902423c8c65f8045019e0b8465d86bb0936133c74f8c9a808b1964404880711b6222c6c18e411976126c35d40299cde307c0178ca90052011464d84cf14d90116620804f003632345bd8f9d18b219643458287073a018400e8c3508fe127403a8cb309ae367402280aa80eb157c4734045803a30d434581ff008a135c7178cc2805300bc00d8c8d16f63e7462c86590d160a1c030801d186a408c64d849d1dfe07bc65980290419011600d8c8d093a3cfc014c8871b5239ec012cf23197d0076345801b16f600742ac8025178a0ad4030828700623c7465990ef0896157c09d81e9078e40a41df8017071e347c16b85cd0b8a173c20d80c1043a2ddc1c68d96804b32a400d8c8d16f601cc01084b500523104024802518b23f7c7c98fff18f6019c66181d525b219540228080804b00a4620801b191a32a425a80730d162dec03a8c7b1cde307c96c802505060ecc1d883bd1976021c2868cbf0e5a331c74a8ea31ea101d600d8c8d0cb212d40109097008b1fe46a68468805332a43458b7b0276351c035916918f63e4c180807718b200a464d8e291966078403a801b191a12d4010804702464b940428c110fee00dc4058ea9002d00a65bd806b1f2631646a38c7b0d1645a403b813b0036323465484b5004201cc23f804d25ca2d446088c1f25b200dc014808309b61fe40f58b90803b006c646801d1fbe316465480a521de3eec022806119362f14251848300fe224a052c01b191a00747ef8c59005a351c62080a5178a0ad47ee81f31966126c2678c9b00ae120c4498d4d1c8e330c1c483fa814b00747ef8c5900ea32a4012c1230036323425a831b197e0094043d10b0e4a36e2014cca90246006c64684b501490076345801b191a31ec00e8bc5005239bc60f8ca925b212d40438077014b24cc19886bb063629c465d8725197d021e00d8c8d096a011c0108fbb22d2326c62081d51d3900a600e8bc518f62dec0148c9b099601bc7dd8cb31f2601dc62c8e6f003632345e28ca925b23fa43fc807f9a9a3b7a014c49b0036323400e8bc5004231ec345804d00522f2c8b48c4103aa4b6474e40299cde31ec00e8bc500ee126c014407796f60a6462c803d1f3648dc18b837d1a6d00a65e2804d0036323401092d91d2e020a00ec061006243bc180801d0eca04ec1e3849b099e005c08e80fd193602c460f80531d12120a00ec06121de1a2c143844b16f63e7462c8c411f520f3c00e849b099e326c02b802880eb39bc60f40298036323424188931a9a442a012c3bd1975007601880610d160a1c1ab8017082a43bc5bd8f9d18b20ad4659801b191a3cb40558329003a326c78e9235201a41b200ec47f093e16045378ae304862a7a00dc01d196e006c7878bc4803b01d464d801b178a0074012849b0052316403b807f112a20340438c1f00a604b402f81e9078e3bfc08e8c110166)) (q (ReplayFast.packedGroup 6 0xbc40058b8e80eb01d464d801d196e006c6468021202223346a68da480eb007465b829f18f6010414e8c59052e31a4145801b191a192c5bd806f1f860bc417d8cbf25763042024c01b191a007465b864b00ea020c64d804910c21a92024c01b191a01145e28021003a32dc02488cc8107006c6468045178a00746648cb680eb01145e2801d196e006c646808300ea332464d4083803632340228bc50042007465b87f90103353446f4075995231ec00d8c8d008a2f14010801d196e192c8708bf1183e31042798cbf0ce61c9c3528f41119a30446a680751966402498c4075808a2f1400e8cb7003632342ba88f918d24b7471181db1869010600e8041196d0116022808114e50116040801d196e01d464d8677008a31a400d8c8d054e0ac462c8c7b0106371c7bf933c8107310402b801d196e006c7258c8c810301d464d804518d2007465b801b191a020c62c829b18f63c8c5368cbf1822021c6598ef10101021e0228c69003a32dc0418c59053631ec7ee8c351e4632fc03a8c9b0cee006c6468885110e36a474c8e7b1882307c0f68d84810701d464d804518d200cc00e8cb7003632347918a6d118632fc6088081983e32a43938ff480eb011463488f90ab21a5c8c680610036323400e8cb70c960ab45368ef91a963eec60f839d0e2a01d46598081186a221444787eb010600cc62c8d9f18f63b0c620804f11cd020e03092b1002e06c41ab8144810300c43b28017027e15fa03aca6d055a3eec38a83170602352c1ce86971df2307c47c855900c2007465b92c30aea30d46208137009e01d463d8ee103a20d5c0ce8017103e00cc6b38d9f18b101d65368c110166006c64680271cb604747934045803a32dc00d8c8d0cf2011462c803300ea0a2c14a8c7b015e2e6c6618cbb0102326c03180ab195207e43278cb28103006c646804518b2007465b8075173632ec0408c111f92221c6d4828b00660a5463d8f9f188219e474c8cb31de22452040c04518b2007465b8075052a31ec145801b191a020495381331936074c659407580ea32ec02280779736316203ac04518b2007465b86790036323432580750d4623346a68fc9182201dc64d82b9010304cc66f40778036323400e8cb70cf2192c7a48075803a0c8465b4045803a32dc1488075119a011203ac01d196e006c646802d009335346d28ca8808b006c7b88c8c8053006c646801d196e0a447b9401d8036323400e8c6900522f14024804500ee316403a8c35010207cc0418ead015a018c0998c9b1822372c72b8e4081070074634807718b200a45e2801b191a133c0438ca8810301d461a807718b201140148bc5003a31a400d8c8d18f60a340418cb30102133c64d8b851f0e3102040c07718b200746348c7b051a01d461a8045009200a45e287650101020e03b8c59003a31a463d828d00522f1403a8c350062011402484d71c6a02067e58c4080eb0074634807718b201140248029178a006c646808118f60a344878f97107e32cc6d484d700ea01fa040c01d18d201dc62c804500522f1400d8c8d010232cc29288871b52020c267807e8107011403b8c59003632340408cb30a4a222c46c807718b2006c646865900921afc390873d0e8632fc65d86c50da9020600e8045009200a45e284d707363bc435f873d066248345604077808a01240148bc50036323433180331f4a326c03b8cb309ae020461a808303f202bc05586bd198601743428f3f183e02967af8cbe810700a45e2807719663ebc62084d7008a00746348c7b07a20e8457f408180522f1403b8cb31f5e310426b8045009200746348fdf03ea31ec1e883a1131a0f9c533407780522f140248fa51936409c022801d18d2006c6468587010630d47ef8fff00ee330c2ac85810caa148c665805f02760f1c449906f1a9a0202041c029178a01247d28c9b008a0074634801b191a3d546e5408188d6304203bcc7b003a31a40148bc500923e9464d8683204e44c42148045003632347ff8cc30a463f046208b8720523c2419740458092006c6468045196612c4654404980520b1c5e240458936011462c866300923e8c64d404980364d0a022c04918f6126c00d8c8d008a01d600d8c8d005a0074634828d00522f1403186891c523abc7178c41186a330c0e881370a52206a024c49b00522f1400e82c907361afc0248c590e7a4a9c77883310e860cdc9068c1119760b84543404980522f14164801b191a198c7e28045a682326a014c01b191a4d140148c7b003a31a400d8c8d008a012403a8c3500ee316433182bf1ead01de0258659051e449203ac049008a00a463d801d18d23f7c62c82c50e7a01dc03a8735197501de162865f1ead01d6147801b191a19642c3804b00422dec66185231cda12e44468887111e07340eb82df05c234943ff87eb188230445cb824b027600dc08e835d02f6060419f821d043e0c0418f83150a9a09b420d8517073a3dba024c045005231ec00e8c690096006c6468049197601d40408fdf0cbe3164661828f0a4639b425c888d110e075c1708d251882304496e8076810332fc0248cbb0d8a006c6468651003a31a433e8045005231ec025802116f22df403a8fdf18b20a3c0408cc30a4639b425c888d110e223c0eb8d25117e1fac13882730e9e092c183925710ce0eba040c01d18d200a463d80751fbe) (ReplayFast.packedGroup 6 0xea443744cf8fa64112265c66125cd1036303840c898f181c28a85e90f4a1eac3b5840d880e10343e186cd0f89131621884751ade19ac3d342b18b5a0ac225cc5e91b1e1e92243c7db1b31121628a925c88ff146c8af40cd8f8a033420381850bb21b243d544198e0a1b3a18ac4e70dca106205fc315001a02fc21f423f8c12437411f447ba38e2e7a209cbc9066e3e3a1e3c41321520f1c7d9446d9d0a238a235c7b91ef5119e32f865d1699119624a8938862b17ac0dd90dd1aae0c5222dd33104490ad63d987b50ee61bc415a443f8c1214542f5820f04724b6c76090dc87631824080823907624b6a209c03f1a5241ac5a64405841e377c85c84e91aad0fde30483b8877714542f583bb0ede48840bb89571dd215521f4c78d1b1d0f1e89e8b4c878b3ecc2f6920316990efe3c5919709d616121ddc5ed0a2a1dbc0bb859f0aa10ee62f6810904724b6c86f83b181a243721d7c51d036a058479843a1979e452a1cdc1a3035a3a12141d09f11c6034486f833e8203040477e423788a2043411b41b3871e11342f582371a3e06cc2e78e85050605d21c7c101219105d66ab8e8682c7051c0ba816303c6061c8df438d886617b49668fb3007e2e3423e866716990e163e7845c87033884471909f25ba34c21bec07b10510db68dd86b686d743747904367830e4c2a183c7af073a0c1a1b1c47708ea002c82e433f82b64792190c15310510c7e2f29322862f179c2178d0b25ba118218ac47121b50c3e16282c309c50c1e3c9877700350bee245893922ae467c28d851d0e7649a438384731bed0bc6245915485df180c2f386288593051c3b78fa0857f03ac118903b107a1dcc4839207056b122c73191b885674bf42a8866b21b50ac605082008553122c8b942a7889e4baa152c60920a50a8e29685bb0a5d0a7e17780e2853b48843b79158853710f43cd82cf083e446214cc7d123250a5e1a8916685271bac3e9907e852331b463a84a118dd0a3e1ef83d913150a1e2f287ac85073a147a680c0833f056c7424089851a02220bec037033e05f213ac6030372361a136c41f08b5098630d85f30bea293212fc41f1c2d0976099823b85ae030211ac01702f6060406a9270844f10bc113421f881e350210ec05904ea372a106cc2903e707cc106897102ae2652106c14f02a627c20f9c9d9130e054457041e180aa39aa0edce770f51075e2f38ea683ab107470b41d3888e348a0ccc5350b6906263018e04825b364468b8d0282471bbc5a640fd859e0c3a067c41d24a1033620985d10f8902be0738134814b227427c408797a23364669828f17c5020e2238d2c80ff19e469340778bc6180c2d5862480eb061c8e440678b5e368a024cd151a22488c8349066808b05bc6ad40418df61de2014c49d2216395c71e4025826e013c3ee401d809e02cc793401b803a32dc00d8c8d004a12cc65440258036323400e8cb7004a2f1465480290ff235346de4029808231ec00e801b004a011426e8ca9191a2f140108049196e43845f88c1f1882019c0258c690d2e0c648b48029171632fa033c01d003600945e2804118f6323465b8bf1188200840248ca921c2307c0428e4f03b64cea020c01d003600946468bc5004232dc7b1801d0036010464680491e8632da023d12d1b0d00a6023934a804b012400d8c8d003a32dc3258029197632a439580250d46358c29f88cd11960064015802d182235346928c3518b204cc179846521660ae47c18cc3078e0e142918c4118f632cc44881f51efa31a2012c01d196e19e4339802518d100a66548b9b18b2019c65f8f2318d200a400e8cb70cf2006c646802d0092011403a8cc31a8a32cc266807e80eb1ce4363801d196e199439780490036323400e8cb70a7e304417c86ee80cf006c6468b9b18b200b40248045003a32dc325867300ce1a8c46688cb1a9a359c6d488dd16a60b7c654853f182200bc0998f77244a307c73d8b61193631a42668697055a0a1c7be8cb3050a112c6a2820d0602330c61a87010cca07cc95e86c30c861d5c1e74067803a2d7465b4049808a007465b80491976019c65f8075178a2d7403b407580ea31a4145801d196e2dec14f829d18f6020c62c4077809232ec03a8c69008a0a2c00e8cb700363234030807718b20a6c63d83bb099a07e464d8ca9117630447208ff5110e307c6d483191d960ee402b8c4080ef01245cd8cba80eb007403a8cb680cf007465b806718d201d614b829100ee2f12033c28b003a32dc5bd806701063c8c62c829d1789012614580450036323400e8cb70c960124634829705220a545e28c5918f60eec01980af03f2133445c8cc3193632a460f872b18c63fd44498c111a9a0bcc706846d070a30d2024c0450036323400e8cb70c96019c024804118b20a745e283bb00c23c8c0fc88bb197e304465487231e81012602280670516006c646801d196e192c5bd80491b9232fc3398723054a00e46088f591f91019e00e8cb718f6121436c40498516007465b801b191a2dec008800b00ce01840378c1f178a326c14f8c7b1f7e012417982e918224b440528fc880933efc12e826106ee18dc31c8d6105060b747734045808a2f1402480751951020e33482f5171e097c006800b07020ddc4708d610c7a0b74773828080eb007465b829d18b20a5c634828b00ea1c9c3958cbf1976))))) (q (q (q (ReplayFast.packedGroup 6 0x257a114c16704510f0e1e18677125d0f0e1f083dd128d0efe6c783c4846b0fd403a8c72827b17d4945408f9d7e1612030c0610c0e04f404782350a2a42342d0857d09161cd211ac13d011e018430388e3046a161c1ea82350b0e018409e88e301ba035404785ed085e11ac8ab849524c2005a11ac061027a08d41bf88e3011e181c1df83c307ab15fc2c0851d092a0aa21e1c08f052617b43d7842f05be1e043c3846b25fa16ec322846722ae122c4ae8cff19fa33ec6f586c50ce61b5a1dfc061027a238c06e80d5011e17b4303820f077e0f0c24a856b09d6005c3e3815b0d450f0e0308607027a023c47183bf0526169c4ae80c30b0a0f0c75f43bf80c20a4c09e85a712ba238c06185ed085e11ac2b983d4811f06bc0d2808e846b42c409ec061052617b4303842f041e04f428a908d077617646ec909f11c6057411a84950a6210fc2c3857b21120efa298c1bf070910fe03a83f518e6167c4ae8c70851f01d41fa8c70827b17b40308607041e1844147909f24a614c40ae813b027a17641c2807507ea10fc8478491a4f631c221fc8e30c0e083c71f8585077f1eec17b43858c0e0efa1bfc6e51fe62d32147c061052617b4147909f11c6058406182a906fe12541c4843f252209fc21d85f51a7e472c3f880eb0c360e1497988b4887f0184149827f00c20e2484f816111c60aa424a80c307ab13e41e1c0eb10290e262f6842f23b21c5c5a685bb08d611fa1c2c6071dba13fc3c0878709ce16ec527437fa13e083c2298d3706fe2dd2147c38100c105766c9807502b90946128834280eb0a3c03a427f8a0e2cda0b9c01b0aee310a0aecd93078501d64c883e315b9018603a896d00c214542f68075041e1844352815d1bbe139c6c784931252478c35e415d887e0182047c2a911c501861c680750c221a94030858725260f54047852312564a4c2c3848b0d7a146c3b8846709b1023e2f6876902d2057400581af22ea124404782010e5e0fb43c8406180ea294c0b98061129a24ac113c41d1c1501be7ca839d0cf2253420e874e80c342c430886a50eda1da40b9807514a64ba43b9838d0bda10bc230822702c20e24154838512a606fc1e8806104fe01bc2dd858120fe16dc73484dc870b245c600892a82e7148c03a8a531f2a22f43f98173070a43544a94385887a0a3c1c2841d129905ce03a8a531f2a22f43f98611075e1d5c4a98f19089a37dc08a80dd02e51d5e68189168e9f10f445a88bd074a1fcc1c247358e6a40fa19fc92b122e4bfc4a6415d885e05a40ae833e8e73171c7d34735a0c63852397c6370d0e11f426f43d58e5e258a1e7c2ff221a10541ea82ab079d1cbe2ca89168e5b10f497b4173841e3ecc0b986a51ba20dfc92747299bee147475a89388e03128c57246bb9d7e1aea36dc0311f651b662dd8b4c8dab3ad435d46c99c7e431235dc9390b0a161c3b992e88d37107495b4679945234d45164633835e1a6a2edc50715d50df630285f315424a3430d88b50de203ac88385d31fd50cfe11482a981aa18ca130c9a90b2a2d0a112c5dd165d01d659d833f044a01d481b86c3238240dc22485f50c22098493f86191b0223c466a80eb116a1dcc37881871dba38fc33c4261845610bc2c386c90cf2171c45a822708c2098493d848b05524b7435d4075889210bc03a85db0bba089c23080d5028e2cb428a90bd1aae125435e8587133a2bb458c83e3083a0df203ac449085e181436a85150bd637648468461046a125435e85871b0201d466a46d58c0a11242fa86110a621b2430c8d8119aa22d43b98187220e38fc2c246c98c0a08ac2c386bd220e122c45a927b04c11b1e1ab924e8d7b181449c8e1d0af5089621782250d7a1b0e2ee8b2c8d7b0cfc2aa8449213e238c0ad80d5002e06bc24a86bb0b0e49fc6c086bd11e119e630285f5220e37e42e3851d092a19e235ec7730de203ac76e46bb8b021dcc81d80eb233d14c621785c70a3a089c23080dd03010cfe51e843f067e14c486a8609041e18442f692530a3a06d411c8eb50b0a48f4352d0b7169a1bac3ed443f885e37648468df7087d1a8e20781448d3f177451b433f867e28f234dc1a5002d19f624884da8cf3005c06a8226887f423421f4531875e47048e78df7037643746e885308cef0f64498433f8aaa432c20790cd0356043c8f2833f0289057e865840f0356057c8e7466f8c76497a334c01300160602093c2e701da049a330c015027a3fda328c76921ae1c1c90e91cd091a38c402e84f51f66193e27491648c9b114481a46478b2a365231cc35107da34ec86781a9089a29ac5d2463381ba005a291d09f02ce148c471462f81da4a3230ac19d0013387c00445d19afa32d22ddc6ed0dca190a1e0ce07185108de20e92b8821b0f043ac9210808f1144168842f0aaa011c11b810d1e0a474c68f40478342056c02345b3884a086a2b7c5ab2095157e2f38555085e3d742308011067d14d621e85348aab10bc93741d38df2074a2a6c7f5102d152e0568bc88a7743ac07187971e1914e67fe87e31c7514de21793008a6b10e4569453189d247420e3c1131a72071a297d149259d14b61ef91408a4f3d1494d4525831a2ff213ac5e717aa118401b844d04ea02dc741452381aa0cfa287c5b31969143621e8d0f20e113c621c8d8c89c7095c1c943a988921e6c1048d151a22) (q (ReplayFast.packedGroup 6 0x3aec2c28dc10b8e174c28d8ebf11262f342dd91eb1a9a328c3d68c091f923f6c87b409b8b4e06c40f881ef18e21c045df408596da0b7c0078085248e3aec93382a8810b169c04d8dd3036207c40f7808518e22efc3808c80802b016400286110b4e2574030805519561f6c6ea860505be15d42b98c3d00363aec04d811f002a03ac27991970f8e10d409e8a2a802b169c23b8c810ae6006c2ba8c3d092a07342ac8c190152013c07080150162060c61781370056185208fc39d0756354463040a9975207e474880a91e6e2eac617828b1d26318204dcdd3010a320404d8ba901320d0a04dcc3d1832013c00681cd006e49240fd8bbf06860b141f781bf09763282042cffd006a2ea202accab22d61f6a026c59315e207545a1404b84264802002c059039a01842ac8dd50096126c2458055009a0e740d8908f0a3a32d464e8c4300ae001424188971c3e3adc61b8183006e026c6098bc7024a047c9464005800a015c2c1404d80aa012c245805900c21564042908f0a3a32d464e804d07e6049a051d08f0a36122c2c080a311ca455a051d08f0a3617542e985c71a621ca404d83c4810b122c6ea8559030e06940d58cb5193a01341f98c7d24da0d0c6a9827f0a7a0df4588404d8936073414580a3178e0134241889b0ffe02147648019030630da093c20303fe026c0c140558096122c02c861100aa06c42a3858080ab012c24586110fb601542c087b922ad015630884310fb6122c02c81a500aa114c75d871d0f0e1e040a081730b7608542e582d925c218cc3d692fd08e6049a02ac059035606bc30887db0916181402a87b91c0505ce3c087870b7606ac0d781a50862122c92791711b360b4c6e892fd237a4b8423987ad024f197c26f40558c2201640d581af034a1f6c24586051c36146c1ad85d51d7e380c8d387bd249d012e4ae8cab0c22257402c86050fb610c402592470362465c3c5844f0e2e11ec39c857f0a36327c61e801b0b76486c3d686450cd619b47ed8c81189e0f3c650802d01860d0c25b828b158628d471c81268097184421887db12ba01846ea805916da327c8b5804b00aa3aec38e82a922ae499c8448495001e4ad40fe4055987a327c30887db00b245ac3d781cd00c20b7c1a181730f72455c6a88c6100aa06fc2c98a070a4e29120dfc28b15ca31c416182b7058a2efc6278a1b037e32820b9cc3d0ab2006c2c08d5102e63182025cb6d0c2210c43ed82df030e07b40258ebb02820aa2025cae518e20d0c02582ab18c107b62c98b0b0a7a2912025c28b039a2b9463881ed056e0b145df8c4f1436328402581bf908202120b9c0550d020eac3bd88f310aa09cc04ec28b06850166030861102fe016404e84cb0fb630da04ec09d0916126c02c806102fe18442ac81bf0fb606dc61b8c9d073a05cc44988971a9a387c1288bc7009a39f41268c4284b3141c52542518936134c26b8c8f197200ac46f424d80b2184404e81bf0fb6018416f849b02fe30dc2458c9d02e6224c1268cc5112e21c427e85590aee006c33f90d30c2206dc1ce87db05be094465e85bb0e961df2128ccab0a0e18c20b9c5590902120c33f805702e509366a68d671e7e09346478ff918b506fe0308611037e435402c8dd50fb632d4130929106fa141c59585951335027630885b700c202720dfc0590c2206de1fa8075232102760bf895d193e14c4617405980c205fc2ac8059073a1e2c00d85710936122c0db809d099506de3d78c2d0cfe120444b88710ef5027603084d900b215c4218848b0f1618148cb8717089e4354923809d0b0a171c28d92e70b761eb433683cf23d63afa04ec4310c0a465c38b844f21aa491c04e91a723d6374c1c182151af24b9c2dd825105fd0276218848b089e18148cb9247013a135c7b08ba906860bac3598d7925cd02760db81bf0c22122c302809d17b2005a04ec56d1b2610c43c58605232e09641ac875d0f3a15f412d8033013915f601d84d317510966218871725ce16ec239825904b6027604e802f2219136602c85710862122c30291970e2e1e2c70d85c70a364b9c2dd87ad0cbe19ac26c457180b2018486a86110b6e05fc4ae8c9f185e4a440f985932326281a02cc7af0ab215f424d848b07ea01d4637805906023aec38e87870f0231e42dd867b18ee120436287031129016602c806102fe0fd403a8c29099615f40ae85710ab2122c637849b1872015c241889309fa38842188b6705be19dc93586790f721e1c3c087bb24ce31e42dd917118ee4bf436286450db919e62ac848b18de126c61c80570906224c27e86050b0a174c28d91b905be1c5c63885bb0a0e19e233bc48b0cee1ee427c46778916023e302808e8ae3122c637849b0ab215dc00d867f0902224c27e86770aee2d9c16f81c1226613bc63885710a0e1e8433cc63118ed19de24586051a62389c5d58f3309ed0166030817f07ea01d4614815d08622d9c2be823500b23aec1549267028214748474059891618141fe834310f2345402c908f1c4216042e992910f7217d485f8ccc80b30a2c2458c6f0936061c68292911a62357c0da8df718ba027402c8f4717721fdc764457d80c205fc30883f500ea16dc6398c290a634a7475881f28997242c4908913029e252a1eac41d09e10aa6168932e845310bc00b82a904510f1624591b9230a132c270406180c2) (ReplayFast.packedGroup 6 0x414a1adc51b06b50eae302837d09f213dc75f8585070a1e3415b43838c0a13e475f8ddb0b090df62458eea852b181427c84f71cc6139c14a435b8f0a4cd214ac68d1b9d0a368ee828d052a46b2146cc53051a319219fcca118e20a5463041c983922eb45dc81df178109462ea8250862b02ec27b42fb84263592140cd512136417c140909d23450bc62fa883505cd0bae2ba8eea856f1b3438f42518eb6106a002c0050f920adc128904523ae45ec3b487070dc6124c31642d988324bf4321870925dd0afe2d3908e856f0014941800504a21f248bd90450bd23fcc708870d0e924bf2152c07507ea305a144c75f06e5096e38b931084a30014126c7d1166d08d60da835a8383030c40a40a98bd23472002c00512bd014e24580431dda014a030c4750cd6235a002c00500c20c8c03080050c2202a43b78d9924421f6c37286ed0c0e4bf46b6847f0e2502a603080050c2202a43b78d99244217a43ed86e50dda347497e847f0b76181c28a80e125ce124c2c281c1132502a603080050c22121c054806080df10f421b8a2e80c301bc03081dd8a4e28f2037c06f065607740308421046a4354231845e846b077403088791102344443b81ed21aa118c03085df0a062cec2f98f951632161c15a41ed8842177c0f6421da1ba05120eed23f00df08f403741278a0e4c92037c0610842049c0ee8061084201bc22f80a3887a10e456c406f80c2177c210800510f6204c5628d07043a01bc04e80a30242385a10ec4210bbe25740f6ce171675049e0308421024e077645e87f323be2b22093d0d500c21084093845f02e710dc21c8abc824f34c4075806122d6028e43d88131a0e21fc408827f0c3a04ac0ee899c813b2cbc0a8899e80b30ad402c406f8b4e122c10884290356455405185c706a23c6431c83f10e51018603089fe80b327d42c98a06809b055c97a402b8be62c5a002c005005601342cf8515211e01bc37585e908621eb43b5876700b101be026802b0b3e1454302848b0af6423c002849b0a420cac8aa81bd1bba06fc1fa807518ba014c6378dcb003211c44498f1518d900ae03081270f3e0274015804d000a1bac2f4843102e61eb4496876b0ece186437188bd0fe601bc4a9878d246a0cfa037c79f00de25b2093c02b009a001493d86050dd610c42f487ad0ed61d9c38386e3092614544c9805916da16148c3878d051d0276015804d000a18142c386eb0bd210c43d6876b0ece1b8c249805920a5026e2ef89fe80b31b8c24987070c0a264c19580651c0500ae02c804d000a1c8430886eb0bd210c43d6876b0ece1b8c383849309f2026c86a828f046a0fd403a927b0aae15046378c7718f230a463686c5093a00ac6a788a0813708440d5918680b3161c108804d0a2a181402c85190356414c2498495024d01662c3804d000a1bac2f484310f5a1dac3b386e309260a940de81ab013501364af806100b20014026832b013a05cc2458dd50c0a2cec21e88f10de246e4701862d09f2174c2eb80650da90276002804d00b2161c04e85871676122c2f9843d056a241c41e8a3d22e603ac49b41a58b0e122c94882610bea10ec15f9172809b018402c8005009a05cc93d832b0c3a22d468a8dd51676075455a91471c2e10844d641738c0a1c343e987bf208a32d42b9862c809b0184002804d0c0a1c348ca87d30d9e1efc8bd84c5191e0cd497e83f30cbe31f465c84b715c905763e9815c80b30014030923f02e6016424581a50356169c8aa82fb0b8e41120d2c17f099643541fa80751851016603092931baa25b402c8f9482e700140d290450b8e06fc1788172837f43540d7c3f500ea31f20d2c005065601840b9848b247e08446ea8605034a2cec2f9843d1f2a23c445a88bd0de234443f9862d09f246e415a85d30b4e1b540de807507f906962c382fb037a06ac2318075167617cc15a89090fe61174876841d13b505ce002923f00c23754026927b0c3a04f40ea932713c104f645b881302372cbc5779233142101366ea927b009a2c6c70b81d508422762026c5030099027638691b909d2122c27c915700ca0cac08d409b87ea01d424840559922328425084af190200d45df40538916181417d90dd021e2f62002c0610ab200142908515013602740e685a100aa126c245908f036232d464e859b00a5049e2f4811f0bb102c601a8eda813b1454308815d036e01542cf848b193a126c1ce8e1b211e0f246358683043a3984180809c8137145430286110fb617a404d80b10b4239142bd81af0926047c70d895d16da377a08fc5e909ce13a46c7816f0aa102c630887db013603840588587087d038621885e90c0a465c38887171b1e1eb407c85ba813710c42f485150c0a1e043c387b90b760c5404d40b18bd21454302857f0af64404249876b0ece363c9738314815310c42f485150c0a084469885d909ce13bc89987810f0e16ec04dcd8f0f59014e2418dcb0902014c635867b18420a246604005800a257a042c4eb0ad5016645b881312c6248c919894c80ab25746554015802a0154250915a80ab325425d8bbc802b31fc64284af1775001602c80050b4e181403082df0ab218444ae805519561f6c21880151922021423b8c81013630f402b80a90f0e1ee43c08d01194a16ec97e867b1946191424486c5112613f436e40a9987a324421886050036))) (q (q (ReplayFast.packedGroup 6 0x12747ea40539636140459c404580ba014c04b805d008a03840ae899d147a2c645648b3b0a061664051895f13fe0ee436183ba8147177c954409780ba0114070923f2506267458c8b3b0a0616644af810907ee3c644ff81ed1b11017602280e100972c642808b36808b011402580538f920cec941404b808a012c245860502ba014c2f6843300ba001405e88e3062a43e202ec04b008a057402983b9034a28f45648b3b0d860e82029ca3d00a6177c6ea90bd1401014e16c8b3a808b093415c804b133a011410785ed0866014c28a859f0712496470d868d09de11ac15b4053886617b42638a3d165a1b0c2ca81ae808b012c4ce80e10c22014c28a93330b3e17a470d80450fb62dfc6cc920b22020fa40db404580a614542cf8e1b2666061c263878b03da01143098a3d13fe108488d40458a2a167c70d878b0bd22dbc65a84832416097c274804480a7131c6ea8a3d13fe2cb42fa84210c8d012e1088525247e4a0c04b80a300964ccc05f9258809717b41c18211071a012c85b907f0dce0174274916e809710cc2f68383000a122c3028053089a3c64025921d09ba1ad4357873b0e820fec5e58d010f5a0f3432140a381c22674292923f2506025c00280a3091606fc07290d500a607b464e8d99182631f46ea83f904ca0a2c1df8ba105862f1a04bd23f07ee2cec4ff85df012d149612682b902120fdc8bb86f110ca028c26585870b3e37544788b3a83db0f7c58241af835e07b226cc9a7174626a2265d177056e1a3496f44c7887210ec512447b887210ec5114383800a0e0c0298043089a012c78c42d9887a0b6485e81a4812f122c21e8605021245dc27b86bb0de213a486e88f1012e161c39e84e0881b001449d44058fa6106421682a521ae171c3d386e721b24bf48af43bf892223c21d5c5df0842463a184c3df07550ace2248308808b122c30293330b3e019402282b30af50eee94183a0877310cc2f6820f24160ee41c4c433217242ec1c443a1888e18445ca88f121e6335437880eb030e1dcc27c83890d910e0e83f86e10dce17b482290b70c0a0eec1c6865083db43cc66a80eb030e07b2184c48b0c0a34546888231045e03ac0c391771d7e1bc48d4858485b343cc47880eb09b10a9621690d70f5106be3e48cd521e6061c075838281c303843e781af15b203843e487d1035e0cec56b41af81c206bc3e887c925060a9428a85e9098e2cdc20c86e7081a0b6431f83ac854b0a941848d9308721b0c19d8b0f09962d02184c33b134d0a9619d8a4a83db181424591771d7e3dec2c240e19592267407081af03da2cec2ef8439147a1b0c4ff90bd07762c645768599074107b621c899d080a17cc30d88bd0fe6444423188b51a2a00ac3b991ed0de203840d7847b03da4a34317922301d60c240c383bf054907b60d781ed000a287a0f6c1ed143d11ee2f9861b117a1fcc88884632432292c317896b08f60ccc5584405835e03844ce8439080a29342fa862f0c3622f43f98463054a0cdc5594405887229342fa862f080a0a9600282a4880b186c45e87f32222118c559833308f50efe76e8c6106723eea1dcc70b075a363c39b8b4c8713083c2f6920b09f2101424983be870b1db43b4870713250386564815d0772267429280e1166e10ec2fa8299154a27fc582841f08c6083c67788790d86345428a8483045e061c1c240e1877226742928b370bea181c14c89ff160a465c3c580e107121b0c1ea8aec8a4b17d409644fd826e00721dcc1af1479057638684190fa64bbc988878125fa43640ae41ed866628620d7c1ed21aa06ba0f6c609077213f40f689fe8a370f7c54b45198bda1f6c83f90b70cca1bbc32086cb241640620dfc1bf21aa014a27ec4fd247e21941a044fd88aa397c0024463887247fa0aec29502b90eae2109230852b10b43b687a684c3107c6d5425f89160a520d7c053000a0eac9418463154a47fc44088770c3a06bc6cc82610d86097a1d5c2b900a60cee70887810e1a4c448b6840721b20b643a487a6857300141a042a59b1a107c49f4265954e28044198960809717b421982110c0a0a947188df71f66012c27386608073099401e80391f650ab62419252854b00bc36d405d8c0a120c6d040538c0a1f24002834106761d1439f8747054a13f43e980431c620ae4156805d0586488428c8d010c5a13d47018a4f09d21a643b9851b1baa14940298587075514966ea86110b6e413c4f7895515363424560451ba2ca3eca28cc48b0926029c01883972512457486b44fd87ea01d4002833b05160d043a3873f0e8a1c8427e80e5051e31d463b8c79180a19cc421853f189237f463644fd854a001405e42a5800a0d0439f84f90926181427d84e7180e1d14527800506821cfc27c8d5122ee01d41fa82a518ba31c463c83092502250211fd09b047d137e03e882489b31bc48bb44cb8b2a149211fcf1923aa08fa262c605232e44d497342b789163d8415b446788ce1ada15bc48b0c0a45dc1be8ebf056d076e83f85ed03b50afe31982be83b7076c2dd44918b2a2cb2243c7ab0f4e17a486944838bd2377a23dca851506486452f44738a2a454a21fc607232d0e0e2458f6107050eae59d8b9515910e0e1d5838287e335d442d43cf8c761b0211fcf19234208fa1e4cf2323e50f1628a83c9078a029a1e4c0350062153a1e2c05f00c6) (ReplayFast.packedGroup 6 0x83c21782a883a305dc12681770f9202745d181770f92011430882b7038a2cc42c781b70a8d071e71b82dd0f2905de04e8241038e05dc02286111662163c0e882fb03b20f7c4af838b166d07660f682a483a3163c2f88381036e2c140e880db03bd07461ef8fb3028e47f451e41c7813a01140e881d91662163c0e382ad123e0f7c1c5923f13f90ab60e3804516624bec45e87f30611071e04e81d10c1e11540ec91c31c420114598858f0be20844120817713ce253c21092fb218e22f454887f3038e477c55c41d983b20742152c537129d090604e82a507020902152c177008a01d41568b0314722ba40c685f5083a06920ecc865013906de0c9818f145505de0ec809d070206dc0ec804502ee28f45988a591a2a22d4361853e84f31f4c20c82a5049f18dc13c41b7947a011415b8b310b1e06dc127846a836f01140ec8b3114b220e468a882710f206dc76c91e9151906de06d8fb3028e06dc1f283331379093e022824f16610b263b3876b12350ade8c5809c83b3011412089ff16624bec45b88bd10261fcc68391e1028e0e740ec83eb222229e214ac783225e436414a4241808a27fc2ef8240853b053c0a88ae683a327fc02281d1049e4bea13cc7091afd07460e88a38849f22d468a8a59147909062b48b30813b2cec14e858f013a1f3c12080450c221f6c1644241853a02740228611049a1f6c1208d991baa14fc45b881313fe47845964241813609020b1c95f165a2a947e989fe81af141c494409d9676093c361809d2506011459880d7206e2bb41ed8b0481af027415b9283008a093c59885b9087a035c22690370b1e083c576895f0e5a0f8c20e887910f621f44408bff1a222164431882710ee1bc43d98ea50ee6140c306831102c62c645528fb301860b343af8371048629e435a853b0a66139c6c782790e310b361888aa5169a03e436890d91dee473408c8ac8856f02741279283008a2cc436182ad02ee0c8c0ef42ad947a3b64576425fa03e064c156424fa5062cec04e8433056e0a742c7853f25d222dc45e87730eee229c3f98b0502ee2cb48888a7904be093c564846315490ade0228241966214fc45e87f30e5a2bb204ec09b250627fc022842103a22cc42c7853f116e22f440988590fe6341c7eb919d028e0adc51f8aef013a2c1c216922106461dbc1a8832f0da22a9c1cc82cd04820b9215bc8b71026341c0a38421117a1fcc8ce91e1056e0f5c2be81d9960a076459645698a7e22dc409857c8aaf0f8c20e84588a5b107c8bc42dd81d21c143878e3708aa08443a9875922f6106c16e91370a59151e61f921f037301d41fa8c388367064c3bb86fe81af0e3c0d980fb217605d46ab840901ae3a140dc905a8a7f17c4981412f825e238a29bc38b161d14b689d8b9e853b0114598417786a205dc4ab8de307d60a7217dc7d305f514663e9917b083238dc074868d21ad143e1fc8c3889231bb43ce86e5241e03e448d431585ae1462189ca9908c62afa068c8e301a20c4a127c35107d6093c1c891f91ed50bee6cc850e83030bec0c04311889a14da164d0b70ba2427a156c7770ad10a5e7a98e570fc107663b78296836f163c92240a3a1be379484f4045933a01140db857903b200140ef81d9000a028c10780450bda10cc47190f916b20b5c05d8519055907660229229008a076419481df954a107c51e8b050bea10ec29641d983be028e4ff8045036e028c02281d1047a177c0028929143a20cc21e8437147e491c51541d18842177c2fa843b03b218648c781d119a9028e02280a3036f1f249418607214a0932051c045036e0b2459d81070e3a028a164c1071e32182410882c8836f01140db8b3b248e151c51e85f5062212442ef89e7139210ec20f852c862322d445e8d150fe647a42c041b78c2214fc3d787db147a0c440db8d991baa165424843118a7e18443d787db008a160c1888879116a12442ef8dd51b32155a188c0450c2214fc3d787db089611242f98d151a2208c411790670f6a03ac0c387730de247ec6a183110629160e22582d1064e0c52248c5f50b061862164c09b0be6165430c8587092227fc28a85e903da10f492592f50bb20b245764595917a1fcc4ff81ed21d9160e0ec89fe8b0328746c88a908afb27fc7eb8aec8af308f402245718f3a329a292c43d23fd14662258dc4862b2dfc767852483bf011430883310896083c92383290a31076621081df062a43a441581d925e1077e6838421062a077c874456d8c222dcc3e88b4a8aaf10ec8a5854fa3d227122a3c329008914fe19880448a7b107c4d54531887647ba292c3fb18fa14364de83e587ca382204bc8ad012d0df62458445046208bc075818709f20df47bd808e89df111c3cd92748907344c59b446b84fe18721f4c18724250f363489168877f37bc79743bb9476140451841d183a23d3a1dcc9fd0a0227ba1d0c3df105d00ae3e7802a84ff09fc4af438b8fa22eca1c4c7cd0a190e0e3e68d0c853b10b414e43158bbe46aa0aec65914a1015e02b815c860f083c92c42d9871646ba160c58925ad0ae62ac8306824f1f2c09342b78f9e3622037c43b00dd09de2f3806684cb0014598425f889609da116c2c11f4906fe3258f10835f0f6411641a58876446a0aec6831e79032621380c881c310ec96a40bf839a25e2051c5792265025e2ef861680bb)) (q (ReplayFast.packedGroup 6 0x22f43f98ac908c615b2271c35d091e010c271858d8b122cb2271c4e306ba123c56480431e6a22f43f9846289c70d7424780430ab2138c56484450be2167a2b6c35d091e032450f4553883e10ec2fa9295166d123e20690b1154a08f42a98a3c832b28341f289f681eb177c293843b0329032e29385df087617d48ff8c5110f221ec68a88131a0a08c4247804f026e032c063815901ea202c40c45538aa627fa2b2c41f1c15154e293843b0bbe17d418091ff18a221e443d8d1510263414118848f026e032c00e448b8be610f4245453d80de117a271caaf0b122aaa0d2c19703490c561a887e92122085610a831484bb4c2488285cf020e024c12e8f0488d7006c61e8565192110360e8899c86fb177c4b942bd895233e214fc5ed02862d3213cc5d512d9096e0218ac90192096c0e884390c261f243e7855912ee26a413c8d991322269414f89a284b726741268176829b024c235404b8872167a021cb31009614f41d28ac900960af402140a9965a164c58c4043808a096c054840d066e096c02280a9081a37540e687b70086382c4ff84e3165a0534552404384b610b422285f5008a169c050804306fa345441e8879120e118c15a8aa6881b17d402281cd000a1edc52b891f12b610340a689608a7b096c94144e39686164c593448b9b2a167c29e44718bbe17744d840538bea11c43db838900a511c68c98cef2432107c4e640d781ae186a183c5070c5d012e126804b16610afe28a86050916028426d8471057e13a414cc0ff09ed012e1d28307166e2b2422285f5008a27fc210829908be21e468a82311a0a03ac0c383e500950e960648a3c860f0af4858817713310af6858804481c700ec07180bb060d06562fa8d15074a3414118893525ea06542a942b3856621e214fc19723020af20b4c4e310d902e61f68351085a083c0b48fb317c20e4491680b9053d154e011801c8a33107c2ee8e0a89b3131c22f44c997b60f76568879300362b643bb8abc871f006c57b877715b90a560e8898a81f71f4c6cc40e98a0e203a064c0e9156e032443280fa82e3162457840fb819205c407480fb052a0a0c4f0429595de10842f981a787122baa07dc0e901f605c407480c9052a49e493b930b0342069c19c846d066e26d44f189df13ae271420f83dc852b03240b885df084210e40e380c3252d071e72f841126163b44836838e82e305c443280c882e303a404e898a81f71f3c57b40e99592032443280c902e215b459d817101f64144074829513fe03a42f9842107122c3c15c9279168903a682880e90ba105c619b80fa82c70ce454240fb82c62cec21680fb160a0ae493c8b3082c7184c3e887cf02c503a62f98421071205dc4cd40c995922bb44af80c901d2093428c928282c707440e340e98192184c8588163087205c4074826482e341543b782650be209fc04d8d8d0c36108445e89eb0fe63bcc1fe89c107ae45320b1d0b104ca0c8c074c4390be227fc3078b2c819313640b187d10f9242c421681710ada2ac450780e9019247649024171a47e4a0a0b1c4d90c1a42c43db91df10f6204c0b1809b0f6e10e4054876f1b3205c49108b310be24a5430a80430e6e17c46ca85870b1a3e842a98b19099213d230aca0f1a122ac20e3c9a7038e26a226cc6130f921f443e781d109b1184e0bb899c8c1f16242cf45d5968628447e98ab28ba305dc4ba45cb8eee407c4558e5287bb0f7429945c58bbe1f3c21e883281930b3c06445b98fa2177c21092948b6f259480f89508b3f177c926459b887644fa2ccc53b026916562048f3a8b07003c00581ca89572fcc5b884ab17d10fc67dd83f109f1066e0d988ab03350f2e7b283ca8b0310841c442ad9ade0ab20b0c41d02c2452a213c08b0b4e19f2012c02510050e3e0498f04829b109c167846310f20ea42f0842710f221ec68a8813126e488c5628219009e032c063814c836717dc0d941c78fa609e421680e904b61c240e340fb86a2433c0d4838f07da03ec848857c819b1c34066457d83f6027c904424f862248ca07cc7d30832093c07c457989de24022b4c09f1a5d048e320812285430a846a14547813e42b223fc76908fd05360a686148543099c150453f8f521eac33291da89730f7c299440590f216fc94c4261883e098201cc4330bda420c01c429587da11341998cce830b10643e090a50b8a0612066c7d30c16384407b8c0709f21a4c06640f988321f4c25c8d8f0dce03e486c425b8fa6096c202427988321f4c13c8c310f120a5229dc105002d14de72f930b082206840d38f0520de41b2299c43d24c50fae3ed83ea89c70d442188789225e435c27142c98bd21eb416482d585aa4622235c08b002d0f362278d7710da0f343e3411f823e13ea1f5d07f201642da169c2d320d90f962d39212872f0e5c3ce910e81f344bc07c438b891618b4991425584aa005a1bad30b02124c146038f031dd50986840911504c10dc621692ea86930f744c84311887a458a17fc40b17010bee1a4906485cb10e41ec8349254614b216ecfbb059b03ac983429b87b20d2414d42b7910641d20b0cd3d06e9040e081871d222502463b48161041e024428f84e70bb10ab67fc82fe854b10c4376865f0f5909a621085fb0711024610790d70ed2058424686ad0a3e13742ec80910c9d0906168844b0d8d077e1fc826883b3) (ReplayFast.packedGroup 6 0x10ec2c391e92326314443c8501028e345468281870196014c07080a105620cf418782c508de1384969848d0c861d9c28b85e90aa1038658a85150c0e414c2bf847325a617a4721855080a717d402984cb158e0e24599405380a62b02065cd05030e449c58c82b1067a0fbc582404f865a2a0a00ec15f018e27fc2908aa50bbe0c0421d85f5023a073406591e918a221e443d8155029634544098d05046200745624023818e008c0278b3701361484070404f8132287404c818302020ad2011c0c7091e03d401185df13fa276c4e4804f23d2187443c887f0772345468888570b5a341415f818713f6065c4f3832d14f20f84121813714021c74305810301ee473408f4137a126450c37887270ee60a82011c0f50bea186445e87f3116e204c21d8cd524fe14840e68022820f177c4d740f58306123c04c8a2701ea040644088771e6a187451c83bb0b420afa07ad27d065a285a070c5f5039a49fc0708619116e22f440987f30047089c011404f883a10ec6c54023809e123c2a78d07158a008c09b8159016623fa063c15f020e04040ca81571659002607a84210bbe10ec2fa8463062221e4628821b1a2a34440aa814b018e341411887b30ac203c40048eb681eb082414d869b01ea21e20cac48f15d904064e58101140d05be1ec81a48203040420f8dd5087617d410481cd0352118c16788791c16345468885930b1234141188187009e03340ca879b05361ed43d9816f10de1bf40ce41a98662274a0cec34d104505be104879b075221bc1a5819c820f057c0838dd5035205bc0fe8157154507f6083815f1baa06a40fe8b411baa06a40b781578876055c62841fd82de108421d85f5023a47a443c887b2326314468a88130a02051c0ab815502963414118821b1626061c00e80a104020f941808b29067a449c1f78b0082df123c54685f5091e05bc30c861b15ea47a4280887915ce2b7c68a85891a0a0fa457441a993923754080822702de37542fa861b23d221e44ac83b91a2a4514909416f887606a20afc0991479041e6ea8587020e089c2c3816e820f041c04c81ff019a02640c18a370b0e48cc40988b725f22932083cdd50b0e057c2fa843b044e161c04c859f020d057e2c3809902be07fc0c181fd1e6a187412e9233102621ec13c8a1d056b118c51042798e3a3aec27c8573148d09765218a410a02169c51941ff891e28a20fec8b7102648cc5224183813226ca0b7c5f50876167c24789dd0a3227120afc587013211c42458a4c820f123c4ee89c50a3226b2074c1830426152204cc059247e03a411e834080b301640838b310b4214540d58465091e4334087816f21aa07f40ff815f01320fca083c10720fa0162083c107154e2f6c15c8a90820f27fc59d810721a220ac688901f17b62c120a2cbdb15fd041e074896d09c603a44918107040e03a480f890109de08f44a2410797b6254a080c48f13c103a643280e91bda2c12074c05924f2116c0838b3b01d249e42478af302022aba074c48f028a277c07489d0828b48a4505410796761ddc80f890310d208f40648367113104062ef820708860f64080829b126a030c563810704ba04d2074ca0b040e0a6c557405980b20e0402c80e9017a433447184330bda43e405d909f02b6437c108848f0c2218348e78143053e40741f590b70e6e03da074c28300b308f402c814512c62aac50385df1a122b3202cc9ff028a016469880eb084208f40649233102621ec13c91df151603a491f8ad684f315b44a2405980b209e42ef83ab047a032421282e5062617cc2ef843d0b8a2a248ef88791b86365468885030b0e0ad454e43ab84f201641d5842316622f6c22e82b915251176868882b1a22407c5854423967e2ab42f886ab218d0eae11e80c904f2081c02c81451286259c2bc893c86272ab46848ace85cb01640a2896284f3281c02cc059047a03240ab8279087a314213cc0c92466204c43d842123be2b620d4c8bd0fe647fa02cc60d1a5608f406480590b7e17042f989cd13da0b944ea4059847a0324189841d028a117c43d881310f234441d58b310bba06a42c3805904f10eae2ee85f10b1206a2189c439087a27520d4c41d1b2905164328ded062608f40d49279084504062f990cb086a103c0d590cd0bbe4bd41d581470b0e051408081fc8847081c0648423167e2c24554829b1595108e597823716010c4e11e80c9035228246f689e9046e49e45014237a03e08dc48441a9847a03242119233084a20ac4098d1110f622dc16080c90bba0c4c29a85cb08ba34ac0d483d707c217bc30c85870b2615a2189d0cb086a06ac86690d501921a6c22e831307ae17cc83a8f950ee6161c87182030203024c08045698ad2080c0508a6e8b971a6c55d84631529108e11e92791bda108c50545b787b214ca2b3c5d51421108e27181091cbe4c2c21a81871422159c43c85cb0846271a2b3cd1111524c6c2b386f11eb5108e21189cf13ce0f646d5457997b625944a885790b6d039e2c183551ab2039a2eac77713d5138e11e80c8891f138c1ae848f0749138e1ae848f1592138c021840d20aa2a9423185d190f234548938b048b9f09fc30d456d88c624fa271c40d216237541ae848f00861564271840d2162256456485f10c3222f43f9846309c6103485889ca89c70d7424780430ab20324271928f1e6a)))) (q (q (q (ReplayFast.packedGroup 6 0x15742ad89ff040e31442d985c302aa052c0628121024a1fd427287e50a9a236c468888b00b618c477a830504d61f9c353836506c2196a04bc04b012e267206fc0cf07a903760118a108097076c0258a3c8107008c59d404b80962b22022c0451661012e4af804b0106103406785f500120c8c576841d14ad035e011899e81070114598843b12be2b2406780ed0b1a1b0c879404b8096292c06b80dd009603dc56485e9004618440418127020e1b44219931481af012c011869f008a037c06780d7116a344406780f720e2289207dc41d23bd03de0118a4c81bb012c49540c7804625b2025c95f00962b2205cc41d018d012e067848305ce20ec40880ed019e03d40118b39133e0c1c28380090bbe0894094843101ba2802011c0b90046033c025848f01ee0cac06440f7817245f456480cd147a033c025848f081a009413280b905ce345445a82c101f62cb2066c0cf081a00944af404b819e036c011804b019e0652025c2650be202e401180cf05261f4c20c86eb0862121c1d6811f02e22b2402589da817302e406680cf091e357406780cd091e103405c8453022603bc01282650be200143058ebb0e3a03dc0758ec723820c9c0af809b0401057e45a88bd1a2a1fcc895896881ef0b442148325064e1a548f385d70a5d03be21483ed042a057c1a88f670fd20952066c0cf01b6008c57a80b9004603bc06680f71aba289a07bc023019e253429389e081df033c07a81fc819b033c07a80231316008c1c08a29086603bc0d280c30172011421d81d90866083c59885f1019e05dc06680eb064e33341e18507239503be1c080b903b210cc10780451662008c0e8817101de249c28381c081df0114067927f01d6033675d871d019902e60ed80ef0171038e20f8a8e8173008c1d2802301722cdc56481ff086217d421c80cf01c6257c0768ccd07ae026c17e86c281c7177c2fa8989129207444ed80ed0a0e472c06ec0c3034902e601181ff04ca08040118ac9087217d445a8d1503fe09941178187224e418445e87f3019e0ff422f83d70842037407b80b9123a113c4368169241e0b5205cc8b51a2a099489390610172254a06ec0231299025e06785230011008e06780f5019e036c0d18023019e088420e80451662026c2f480cf099e080445e87f323be0ff41f08ac9064e29e2011c1a301ba033c01180090819008e0228b3101c648fc2f88b4104fe283c011809681c7011459885f1083a3754067872104fe080407188b7117a204c3f983fd07c208244e983271381068e1c080dd81ba088c0228b310be210740678a3d02de05dc58240dd86ba033c02286c3166217c406e841d0446068c109811f098e16346ca421392d6084c50741a3883a17c43618721040222dc40981a3041348cc59641a39366082449140dd808a2cc436180dd04460a4c4d3896b04fe292c01181c1034503760228b310be21b0c1ae80cf0e42080445a88bd1a2a1fcc34d821b044610cc10782a91d761c7406e80cd145a03ac8954223819e0886004899c81bb3aec3c187890e3a10cc107837f0552040c90783270db244bc0668ec70cda0374886421b883a13620e0c433041e0aa40678ebb0e3a033407581c111c5084e0678527147501160678045000a0022104c43b018d08062f880cf0b9d07fe067848f03fb00244c441dd84ca00220edc0cf01b507462ee8ae6819b033410f4097812e48ca0a1c0bb028506761ec819c8353159c50541a58bd649ca0d1cad71a7e0bc406190af0045067620e9216832f38348158222819f4a0c12680cf0f920cec598418583d6485207cc0ef12e9033e1269283030a065c07d80f9160a033c5764197830a16343e4917f0f9210ec7088773165a302c5824185a47e28f20c1c1a31e51036e0128612809334546888049126e0b7484940438892345468880490462424c47c82cc804b0024194802501b610840c18ac9088a17d422f859f15da21e40218d150b1a449c82a8b04804b036c2108183159211142fa822b0bbe040408e84d918a221e443d81551a2a204c6828231004a2b120c1c00901b228f20b4c44f07da05a206cc53701b2071a08fc4310dd61f4c243811e81a7034c29d40db93fe002406d842f0442056c2aa902f01a616620bbc4310bd214fc24884310591057e1f6831482b33ff4156415788720c3209bc5f704bd038621780e0823f1f4c0c2410d81de0df2081c2130481040616f800881ef0d7412d404386ba010a04ec1cd013903d60e6817681a7034c16940ef839a0742071c7d109e1038610781da819b105408640cb8516104a063c7d1252901ae0358d7a8153160c0fd40998276072a004c009154900760d88d2e801300740048099015205ac81f80e31f6502a60af801d0012031c361848f0876107c2b2858701522cec30384190fa641fc85b86e708be1dc497e88790eaa345498e40a9815217d415991e8818f02640af86c30aa6257a04cc009213e238c0cf907d071a057c00e841f084e02a43618e0a803b002483e801c804716245a0401d82be2cc42c686c30ac9002600e8421001203ac0af85f51a31007600480eb030617d421d82311a2a21e48f489ca8013002404c81dd13fd00264af8023019a00740af848f0f6e27fc2ef8ac91c162bb459d800915490096077802480a7068c00b4023966e2a94063802302be00744ff84210bbe) (ReplayFast.packedGroup 6 0xa2c62e8683013631b401d809d182d00ee6248bb918e21a0c00f84a91b9636dc449811d024a359c602803b016e082c63b86531fc9027626a8c7081371a0c2518ee3221501360028b3500874284598809b0086410c0c4804d1676081c0c49033208602748fb823720862c1204ec5f702e6107c55b8af515ba0b3c3e686f920e221d42998905073e4102026c41f142227844f58a0f0f9a16da021c9ff008641dc5768b3b0bfe15bc1968b37009a0f8453c4043813627fc103841f098e010c5148a4d144a17dc167907714961f34838887503a6240448480eb10b21fcc136907306be151c50c4043813627fc20f85f920ee02e402185ff213215bc3e4809d0235010e2f291f7083e17fc033856f0086093c5a040b995ee069c55b409d905a47a204dc05b154a026c04e805915ed027604d89e115e62bd421085f707120ca455b409b800a2cd42f2809b208e016406c8a4d0876046c409887b261e0ccc542409b800a2cd42f280d9208e107404d8a47168a17ec1c4832915a1026e0028b350bca026c0338a3d065227fc021c7cd0bee1ebc20e809d07122b3491983d707ba010c415404d8f9a0134596409d8f9a17dc20e804d07122b3204dc005083a2cd42f28b41141e48cc8538310809b17840264097800a412459a4083800a39e459a405b800a41dc59a404b800a2c8a023c1f7213d011691e8b74804700242f38023209a2cc2011d0b100b6008c00490ab008a15643ec80470095016e02d80830012179c2ac820f086641f484f88e3017a43e40ad9225017617fc2ec929f09ed020e02d80450012008c041908b0011020e7ae80130aaa179c21784611a1603540fa81f720f6119c19382f31c1e299202dc277001101160418044808f112c107843320fa427c86f90b720fe056c332877106b235e416b80170c5639543f44045801241dc02c80450012008c3268047149a08dc5164047883a17e40b78b04808b41f40048045208628f2022c0590012011c47180450011011e20e80230896179c21782d11eba118413d8327028e011c21d931308bd011e168843b041e2a1492783e120e60d1c43d886305122dd2022c345004629ec219844b0bce156410782ff21f235e405d851f21f900ae0028b0c8047008c00490a3156e002402380450055011e02c80470012428c011855900971e4c1c7404780b2002485180230096016c02387c911c641fc06186d11452418441b8859216a2a3a023c0092146008c51380e3008d016e004802300b6020e3e490850011016e7ae81ad214628a421c85f901da011c8308ccd080220ec41e83d710be241c185826707a21dcc8338aee80b34284004404b8012428c011894c808f17e452b40238012008c84f815b008a238c83e84330bce180c2ac820f0abe02f487c8f210176176414f866f0a3d01163ec82ee8057157c1a0402380462b22012c00515a9008e0048a3d083a17e44af85ed214e295a004cb35000b012c11e80cf000a123c025832b008a011c20680090bbe008c02c85f1087a00942dc8259161e1ddc0154025819e10340128928808f033c206802300b246d40048b0f008a103402c80cf236a0094994894e808b011c4d78047019e10340118059236a279c004c005081a033c24780090095008e0118a3f01ae033c20680250a4e031a004c10301dd00160ed800500b60022002c005052900262068009012e026c02c85f1019e177c00285db0c3622d46888083203e011204dc0051291025e00280c88107012c0418fb1000a289a041c0cf0a4d01164a3932915b5002602389e1000b076c00480050106177c067843d24962672004c0cf00120014041804b065610f42ef85f3019e09fc6e1400583b6011400280470b1e026c4ba4005819e036c06780830be6025c002809d0bbe186445a88b71a22204c52e8917218e02e44c0409d813a00160678059000a3cd445a8d11203e2c12002c023019e0024002879300b2011c2ea801a8173033c132901f131d027602380f8812f025c0418047021a027204bc083012e026c02580cf0012177c02c8f35065622d4011861101721f6c067800900960b44218844b0bd21ea43d587670b7609f49218fb1019902e606780090096016479a832b116a0b44218844b0bd2008c30887db0f521eac3b385bb04fa490c7d8892a8137037406780090106011c025809b01720cac50740dd808e248a06bc04701b9027621e841d0be6033c6ca4097808e375406780970be6186445e87f3087a107422f4097808e375406780f50046035c02c85f1027a1862023c023013a267404b8046819b09640ea4047819e002402580471479025e04b8059019e020c8da8b04812f012c06780090656025c02540c980462bda04bc0cf00120b4401186110896025c31b87db01c1025e08885ed05a210bc107844b020635e492782290e3609ec08b821e80b7012c067832b001101660678009004a0992025c023013a016402d85591306016c06f804a80b3025c02d804b0046033c064811d04ca01640668984812f008c04e809681bf008c26440cd8046033c02c897f0b8a25ba05cc5f3087a02e2064c0cf01b6016c06781dd1219031642a827280b7008c04e899d019a025c08e80cf001209940808083088e17cc3cd804b019210741c480fb10f221ec44087f31a22204c43b87b50f664c3437e86fb0eea026c06f8d950ac2)) (q (ReplayFast.packedGroup 6 0x20444940298012415c0258093016e0354014899d0f924884063ca3d13fe14c45964089976e29e2039c72b0e463292014c2f5004a0d4421480090106024c01485a90b3a01cc7f38eab073101ce04180290a42024c4ce82f505da0be406380d50f9202dc012835108520d742c382df0112106c3ce83b5073205940a3817901a601cc09a408996d2306c5b1402985da020c012835108520ccc014841b038629e2014c2f501aa1e74214802506a2022407080c706ba0b7c1d983b7003600a46338c4718be1d343b1836e81c3038462b86551895038632c8657191500a619b80d5004a1bb406383b700360ed41d9809305ea10a41a8879d0732051c044899d01061f2405b839d0b0e0ccc16f811d005201ce03981e7104e21f41fe40298d0203846938029175d03866278bb5189643d425a80df176e401c62640298d02349c5dd8bbf005229e45de8fc5176d035684c8008818f02dc012800920ae012c0418093066e0ccc19480c7213231dc63885ff01aa2cdc395872518ea0c0c63c40b7866602dc53c40d586a210a422783cd05aa1e2c89787b904ae47d41f883930a8a300c6f891c4818f00941a8842900120bd41c9879d213102de04983e7133902267fc83990cce0382043c0c71ad100ae2b5929e804b020c2c380930666267409380870112009401590570b3a168c4f38b0115f2108426f4025810e022419983290502024c4ce8127016e077c01240b78106012c043808906660ca41408093066e168c1fc86bf147a2674093818d187240e48d84089866629e2043c33301262674093804b0012415c0438b0313ce02dc51540878126012c199899d011207140434089836e063451c4087933a049c287404b81260ccc6f6899d024e0ca419983370106002482b812901264c2c6f69339133a047c0998b3710ca18340438375009618a478f83f90135021e1948333066e020c00490570252024c9858ded2672267408f82f905e604cc72f8407081e421c08488650b52365c1fc91f7024a03546148087053a022208fc10910ca4c2c6f68587026a04840398e350de239442d4811f0f3210840938825022e006a094c0091cbe10442038865261637b40418093066e0ccc2ce85750b46056435f83f9133a2cdc0258127052102261fc862301122f2406a9221136a26fc4e183db136d035609383f91b2e049406a40899e3e0a94044412787ce0f7c534412587f20e42090c109261604d427c84cd1c69047e50089fb13f2066c4f3411796522c043bb8b2e822717fc08140d98bca4132049c0091cf2016408b8009066616940498097950a2a0415c8a688127047c06c869d065200242d7833706661afc04b80930225047e08b8329001216bc06c80a508ae16942f2833706661afc82b80930236013408f8121070e0dec5db8b5f05ee426c09a412188620ccc194828705f20bd409a909b176d047e8d88e0f24ca0bd416d4117801216bc08b8b18823729bc53a8a151372296c2fc8580822f10c400482a70b5e03640529057066e0ccc194811718761a744e08a8504d2297a08bc0090b5e10c408d83ed06a2025c08f8337022d046e00485a520ae013206cc00920ae025c049833706660ca406c811a823f3fb491384768237283c2d785a5009a2c94210847b0d7e292c5418b4502360f5c1f6845924762c3a08dd1b11c1e3eec7f68014822f0ccc35f80931786328425a8c8482272f0c65084a9096a32546428fbb1fda2eda049c0090bca024c82690a1205e044a049c0931bad044e19b8329166e2cec51e85fb022627ec2c08ac6822717e4564858113fd04462e48f24821b171c2e681078c4a0022081c5af01ed03ee851899c81f32bd40a98a0481eb10f415b40ef8bca4bb2052c0a50011024e045809303de07d409981310d510296432927901b24584819860304221c8472f8109261603bc14181c70ade0dd4207840703d607c431480f5014a1eb45318dfb265502968698ff309320292025cded164e1f3407c804b132e2bfc1ef8b210a660ffc91c404b828a012c07c930b03424584236804d085a179459387cd0c0608444fa8b21084214cc1eb8e5f1b4603640e3856f081e07ac07a40f9a61606ac4cb804b0bca4c2c0da80fb164e1f346f68077087203e443d88131c32040c1ef89f523de2c7a081c9e523c22bea07dd0df076103e657f87cd061227d207bc5e50c4903be1ba8da280ef219403b90331bda0f7203bc07720663864566407780ee40cc4c180ef01f203ec07b40bb817618aa07bd30b030e435481985e5264603dc4e941018f9a2b6207dc0ef07ee03e68198ad081ef10845618abd0b2e0e82077c86501de01dc4ce87cd0b16144409b90331bda2af2077d03315b101de30182112086458403b85211cbe4c2c93c80d9038e0a0c207840701de0dd46d18e8f03e2010c07ad2af02860e5203bd03300ee2b32077c5e52659038e2c580e281db06340ce8405035d038e1f18153262d01ae91b806b195d038601f847c81131ae46d891cc80030e8c3a692e30efa0004479885501110016002850881bf001428540dd800a2d2206dc3cf11f9035e1fd89bd01ab02fc61440cf993231fc5aa8c2c819b30bc61984a7185903266538b55185d031e2d48ff8817717f4985810905d618a205cc7c920f102de210859a813b108476a91e081372ee463a84c118e100ee5dc8c49003e) (ReplayFast.packedGroup 6 0x4e00780130155034e3e68a4c819f0f9c54140cd819a0f9c1a440cd824e25f203ec07d163100d627080351631032626e8015802a2c6205fc38501dd024e2b88ca28103085492a406b83160d2c0a48513027101862fd812c80bb17ec3e6812c80af0474011404b839a085c0a783c0806b00d4035804b01022faa02acb4b207a2c3a022c63b254100fe5a59067149500662f28008800313e4022801900160004226845508a210d4203840f013600244ce86090ab20424119838b007e01842ce862d09ea384c23085d30b0a2e641e7847500aa3b1404980bf051601746148c23185a30ac61383f500ae0d74129883f184a1964125405d933a3b141e7847503e6094c02e839919121e7483b8c870e4a032205fc0ad07f24a1a02ec0190516094c1cc879d248219c4343805d192e32546268727037d0176240889302ba314c02e8c54812730bc6488ca5190231c40f9867b09020fe412988930516057462740558c5a1184084899d012641dc06d811b00a9024e3168e1301ae1f2449191ef12c50186000823322ad00fe000823322ae00240008407008a00dc5ea803f00620e2c119844d08aa10d404d899d0c12167427a85d30b0a0f3c04940458002103c05f804500c102fe004860909fe13a41b540458002113422a840700121824084810f046637dc28e89390b0a167405f83af0bce011487c40bf8c1200041198df70a3a161422a844d001224e41e7811507163f9c2ce809b0212029c21a899d012741dc47e80151d8a27d404e8b1280c3043c10e8df680030004030800880eb03946b98c0880c3397c11e840b081208449279077068100ee57a814f01f100960a88092800b11d46b78faa8003405c0de8001013600244ce860909f218b427a8d010212043c08c8111226e00ec1c580791c32001401280ad047e01d406780151fce3fb403080df017e0332067c2e901be29ca03ac09b07f1009604d80090002405c0de81b50376182468084f9071618b403c8e19000a046489b81091bee01d4067809b037a18b43048d0109f2046489b800909ea04442bb82ed055600941fa40cf85da0cd48c18b3680eb0f5c4ce833500ea3b145d3811f115e0052002c4f90212046489b899d0e8e3c7c1748e6f058e0b1400280d71d8a046c03d8bbe81932bf44f98b1d086e027203cce13001100ee2f3831721f1001601d8c6e800308f400482110836034c1c580011cf216745d38d6f06f60a1a000c0d30422106c36f800920ee0e2c30491c31b0e397c19790350bca026c2ac8da31c3241e46808577000201e4002811b12bd001600d8343051600141bc817d115e4a92002c01906ba0a2c12980c906f61e7463c8c6d189231dc3928004819303840648c4b189a315c33f84811b5230944438f3e8193033c125867f255a20fa03cc41b00f231c464083f906ee0de41bd828b0192313a03cd149133a048403c80ad058e0b0c672407980320d7400a86bf05164acc12980e5189e0b7c15282470c8620fc338868b1b5201e45f4919917ad01e603c8489192104861bc88af19c2338c2518bde800326741f380d71d8a01ec08d811f05b22e4c4578c4f1dca00545fc8be917ee0ef433f800117ad047e4ce80d71d8a046c03d83d7177e46dc01983970681046e2828b3681bf0a2c2a540d787be254a069c2110836034c00485e50c1243546c39077036a035c801863b0c8248aa069c0df001240d404d860901a605fc82c9017037a050406b807507ea094431d857b0b46056435b82910419037e304863f1b0e035e0de823481a71674783814120a5026e04d80b78b4a002204dc0090c1203da049c42122a2477a040c06b094e2fea035c035009612f42528bec8097130425f82bc806b12ac5b884c3095a33c2014c5c71f31009634c8a4e8043024c4ce80210c6e00a4199809307f6002482b80250096020c19b83290a1a00d42d4806b01020a148b48013001605ec94340818d7e14341fd91b1013629ca035c5a90d7e34cc1fd81310792034c27c8081016d00d601080290666024c1fd80090bfe00940258083066e0ca401a806b02620f240698eeb09f202dc31480819bde1ee473983d080d700d4014800920ae024c19980d702fe1434010863707f60ca49439169236100d6014800920ae024c19980d702fe1434010863707f6020c19b83290d7e135c331928722d232ba010c0290666024c1fd800920ae00940258083066e0ca401086bf09ae1ae488485a90b461a1c4ce83d101ae3894035402180520ccc04983fb0012415c012804b01060ca401a80df133a143408d84dd004202046368c6f1772148414b411b8666024c0148009133a143419483370106012c0129057006a0fec7dd81210b52167408d9135023e139c48d411ba362026c08d8a70824314341fd817f01ae4a1c5e485751c4a098a08fc33306523eec0498009133a020c025802520ae00a401a83fb0bfe131489a92e7123613ec31e82d5020a0bd424c8bc90b52035e0bf80d681bf0ca419980930106012c012800920ae00a401a83fb133a037c28685a90b4605fc23e8e25250d037e1fd899d1fce11d423c850d250e1674712403587f604c41e480d3016e00d4269847881a71334777806307a202ac2ba8e24816f267428683fb023a3174637829101be31c2040c99d0a1a0fec63a402182fe00540f98c2b18662eb461680211ea6))) (q (q (ReplayFast.packedGroup 6 0x5241e84039826610541ab906d02990056099801506ae1c540a64015801216bc2d2813103de04f401c8f8d1be5004600e800700122674010835107da0044050808b002a16ac2d281ef03ea4b040b88331007200a635f8114802b022c0998131001200840148111002a05348488182802b0fb41a880c104761044205920903d247c2008c99d000e002407d801507da002410181ad01564244088814b07da080c055816d036200440294015933a001c1f68009003a16bc2d585a520ee2e9c1a886bf007e005401cc44b11f20c746f9401d800e00244ce80210672027c1f7801d007203ec1a880830b5e16ac5d3804301920abc15d910300d210b405183911e5607ac1e840698b5e18041a9844f030a0db2021c0090b5e027c00e83ef11f2010c68d805391f200240108047093217fc054869301fe014c1e8404780d20552021c021001223dc2ff808c807300248508038803b169400e403d83d60e6c71d4039933a001c1f7809f0012008402385af0b5616940218539007a032401c88f9059500f6004899d000e011c2d585af0b4a0fbc19c8021055e440c01e4047813e002400e908b009900f6023868721a600f2023c6b71fb6011401ec28708123a32003c99d000e020c01e80090b4a2cc400480210f6e0f5c00090a100de011c5268a2d0a6601963e480d4808f1edc2e88458807b26740038047010500d61708732802f1e74816401182260022003c009133a00040108035013e001c00b85af0c3e080c09d858303960044032908b015d005e003899d006a027c004807100da00f407d908500420ce404f88f9001201b4000803d00ee427c2f385ab0c42005c09a819f092e00e423382ca80ef160c0b381fa80db000410180ab00da026201ec0010012027c2d5807711f200842f280d50c42023447b8499059618fc0a8803d002e02a2046c00b020a02a2038c007133a00d4046807101aa0024000809f0b5601dc06482bb00121f543e4804d004200042168097028e07ec073919b026a04140e54097801216ac00080210f6e1e4c29e801b10f606a440982190bc2045a038d09f133a00240468035013e000400385ab00ee032415781eb02b611b40978070811b001c4ce8035013e00240008203015604ec0e5806511dd00d6004899d000e00d483b80090bca368c00490a101421afc04580210b564b0404b811511f212641468637204900d602d899d000e002401a85af0b56023435f800100ee0322046c05b007e2674003808d1706016c01f899d0012001c01a85af004202942ff810b210a02a2052c99d000e00d402d803f001216bc47c80210c42042c05490a1014902a609a81590b61029600380350012188c3e4899d0b5e016c35f802101f6065c5e48a7714ca2a1411b8a68811b000401081fb021604d484f80e6802f01a407f84ed2122005c0ad80e880ef11dc3f180a8805b313c50d802d17c901460288ce702422f9a028c12d02bd00d60038009133a000410180ab0276072c03680510c561d1c01a4051933a080c0038001015604ec0e5806d00a22674055816b00ee1afc01a4077871a136a028c203000202ac09d81cb00ca00840738134800f267406c80088003002430180dd166e21940004005824a2efa000cb3b000200248fb80a5133a37b403b80210df2001428d8007155e12e41ff88f4800f00846f68005152d00063908009063e0002002c0090e4247dc052899d1bda08f401f828b00ee08ac08e81ed083e0b3c37c879b087209b443c887b1a2221741d388590f6241c407e81570d02170402882730fce21344278751101a03cc00380b3069e098417182450da62302000c009261606d405d8e191cbe101c084823d007e180c07b85750c46000427b800501ca13a404680c8829f05945df40ed81da053a08ac11502e6321407c8c9482e704a408f8c7e82e30fb41a881fb0afa027c20383ca822b32446408115194105be168844b1a7206020b4cced19ee04645fc416599420504640415f97de03e45fb415d91f20f42081c41d064102960048603020602920acc68f09e612640aac355026905460fd82050192039c6df8b6b1d6a04d2021c5a5008504f600481f91cf103b60768129027a327a076cc8301da32020a7ccad190a012c650414b8bfe0a620a4c0451e71051624d846882871a7458c414189762c6209ec4b7163104e62828b18825b12d458c412989662c62093c591163104962578b18824312a458c411f894e2c6208dc4a5163104662518b18822b128458c410f893e2c6207cc49d163103be2608b1881db12f458c40e58e760efa06bc4d101ad03860e6850c81bf1f3429240bb8176002206ece05001101de03b800881b70dc400440a380323b92048c019012100c62f38e3b0062231a025c4b1163100fe19e8021068500ee115803b01462d2c8d2883d120e036c3e4803f009640f206dd1a510721fb46cc8b410366012c5a240a380760f7c06e84410faa36645a0809d210a283a01dcaf5083a028c01d8b4b1aa603b456b403b95ea0f7c17d803b1689028e06e87c90faa028a025c0dd0bca41e406e87c90faa01845a5403b831a0e740e6822b01ba0d741f183f5083a06e4713804b0076283c81886270f92028e6078b4a807707340518d97007630a206bc99d0b56355203dc07b1631025654287cd1505023604a808d002d02ae10281c91339) (ReplayFast.packedGroup 6 0xa488181148053007c01482f505be0a2c015801f005b0b1c08a402b802e011c627801f00ee032432e88fd009a0044345816909ea00e43388bb1007601643ce85d3008616143a680270cae20fc3f586351a4a09c413986f5073a0152013c02d24b6313a010cc91003a2efc64081251fce328461781cf012d007e00b807700a61b443e4801f00a21a4c3478497092601640238b310042084411e8f171b0e3ad4276844d004e35bc015813f012630f400d83dd190230bc2b180550a521cc45a14027966201bc4ce8059187a006c65283dd0326015437c8b108043007c02884931662011c00b86890d2e0084037899d187a063c51e4021808e005c3688d6f0b6a32840498c3d029e31840fc81f5142631c200fc01700ee014c01087a30002007c024820f08c202f487c80271e1901260238074803f011c008801e8043004400b8021008e012400fc0b700de0f4c00f4049933a008402382df0022005c368879d0b76012403483d3189e021c0a740698126328461e864900922cc447c83d30326318403f8bbe809315cc23f835b051d007e6b7814e802f005c024806900221a2400f4069802e03b2024c049002f35bc034810d002d012e3a080510021007e0258c83192603e464f4009803e002204bc0d7001100c60188008810f021c00440958ade0022033c0670011023613a800881174c8c004408997aa0022041d031001101f670c800880ef188400440718b3a0022037c5ab001101b62d4800880d717fc00440698bc60022030c5af0011017e3ec800880bb1f5400440538c460022025c04b1922043c640404b8236012c63f40518042298a027cda30011011e023895e80231afc00886b6801b0034005802f02e901263a080ec806b1afc00888fc803f017c0244003883a054c1f1843d0b1617dc3e6838922962ffc0b080f5020621e443d887f10fa1bcc37b801f0eea218c453806b0fde209c1b9852b0546078c20185bd0cb2064445f88010dd220fc443880d028a01f403d812d0282092400180350169013671680111e5d01262f180a7267216741e2404782722cda008c2c50022198c32e865f189e028c5768c7106d2329a022c01d190100e601c8bf4807b338467182c7007900ee01d8bd6807b04645ef403b99b6046466e4039807233a2013c4eb010a066200ecbbf02323242008c6b100222cda00acbbb024231fa008c6b30272001e4af800180222cc400485e51b46001c00083e7008d004e0a78013177604a45e1401381de0072000c027001216742d185fd000e000459b83390032005400986290f92031a00ac009004e2cdc19c85a30032005478f9078802b00240138b37000e073401d833907f6006401e8001019200542ce80b9018d00f601380090b3a168c6aa92c11fda11dc23a800b0c6e2cdc19c8331050a022201dc027001216742d1803d1aaa4b0423b8475001618dc59b833906620a14065803a807b009c00485a300422cdc01e813318e231b4602812901f231d46378aa50e8608b45ab403d8012168c5dc804518e1009e3908027007901160968c6c802b125400a4013800e07340048133002600c2013c0270f9201140044027800e00ec1f387210012168c19686bf028601f4180859d0b0e04741fe8bc310fa04c409992c1104e30746068c8503ce079401384fc808b006483c403b808e0044003800100120134024804f098e011401d83390fae075c540903100a500ee0268049009e01143d780070002131c023801100422d14558803b15ae2c3c167852d0f1610fc43c86f110ba37fc18680f100d1013e0008a190672292a024c331009d01160268051000e011c000806514920ff403080eb10f234440248339008901260088007039a002401f8a8114d201241fd87d9017d014e53e809d138101460b18b4a809b001c026805900a20174196805280bb29a402e8a8480a700248fb805900a5014602c80011432034c1968052809b011c0088001009a2a04523832d15a20e0c02c8b46809b01940288009009a014a034c01b0ef61a0406288f280a7011c1fe88791a220004390804480a30cb453c40478022001c0e6800100420f5c02d8047065a033c06680e114322954540844b06a201448f48879188a2a143c5843f063635da028c7c90f9a364c542404d8faa364a023c05b007b00f406a4045947a2b2459b9095167500f65648b37000200840048a3d154a1f2423188791a2242543ea8b3a807304640968cf2803b32140968164802b179c0684011801241dc0008a3d166e001c004843b14b220dc68a881310f2155c008842123c2166c95583df0f921f3400a90a115ed00566cc8b43002a2c2a008c021154a10ec0038a591a2a21e42ab883710b22cdc20f91e901be166c1ef83e7002228444f089eb002b113c06d40118f92107c004907f11c6428436880c3012a42041968100800f020c4ce80070022005400485a5007a013200ac99d000e00740088015001216ac2d7803901aa18843118f1f019211d47fe8d6f0cd604d400485a521421eb406e8045007e0c642ca404380a233d45fb811919d500e601c80090b4a16bc47c80212142427c0fb83d10d263a84022878f20ee048a01cc0090b5e16942d588f9002a008402384990d26434c2ca907714c60a1a00ac0090b4a16ac2d7813d011607bc960801500720f2c2278043022a38cc0ae4043a1de)) (q (ReplayFast.packedGroup 5 0x8f4033800f933a2cb456485e100490036035801a801727fc001c003004e003c000800700b6015c001800d014e018c66b804f0016045400b84f8801f001c02b899d000601f4598812700f62f040058012800701ac08380070002000c04583c700ae003c0448fb3085600a4009400f800e000402d83c700ae004c0078cd71b4e007400a808e80072cb403580030037006c083400380f2000c008c05d1675000e00080071662013c2c380790056015c4ce8511026e238c2198011003e2d64001875f16e9000e02d8021011a2b740018b0e8043016c525800314510046003800100b601ac1c6843311c6427c02b820f160a00441a0802f004100ae598802b00d62cc401680e314b2345443c911123d2017484f838d15662a1457b802f81222dd2016c00700ae01644d4402b800e015c4ce805b000e000422487af00ae083c4188b370066344c84f88e308660044564400580d60014083400381c6000a011c0710909007e00f9252801f0034007402180b600fa00fc001004500760008063236d006e00285b4802300dc040816f229d003e007802f0061002e2a1909e800b0184037800500b635540058010800b0184002800b83de002a009c05b0021002e000806f00260074005401380c202dc02d8f1d006a011c016400b80c20454030800100b6011c06a81f900c202dc0058c81187a328c650864b0025005601a811480272db40298f1d11f238cc0108ca118c20cfc00d80730055004600a8011002500160e68005003e004a019cb050eee2cea013c06d009d00160138004802b0054022402d816e2cc40f7846a805719d43508dbb03c1009e013812101de3252002cc91000a3282014c6691d21009e5e1811f1779005600a812d01f22ef2010c063010a3c0a00fc99d00de02dc1b1401d89a64b02008c6890021005e34280108017007c02f80210096002c76d801700a20072010c00b1db6017c00f8017008e369c0108e29029d0086005801f002e369c02f80471db6032432e88fd22061afc0b482df0f3a010c3a6828b01920aec162803d189e447c013400b8002002a00ec4170229002e005800f00be007c00b80530da2011c5b68021003a105c7158e290aea3acc8948f0311f219c447d8ca10b6a006c1ce8ca518c2024c75a85210c921d349908761029e23a40198e5b1a4a23b445f828d008209ba00ec017003e017c0238021003a02c401680ac803b32440108bbf003a04946408ca1010e35bc2a0910300221a2c6278071194e0b7c3388c610cae4ce41ce8d26804301bc0f78d6f029e3204714801c803f017c00b801f005202c40008047004230f2014c01f0052012c08a4029803e) (ReplayFast.packedGroup 2 0xca0064002899d000600044ff8a3d236621e443d8d15102629648f08b31165a020c0118010800301ac005809500b6001c03580010016009c023823d0006267403d89ff159210848ef887f102204ac07582391a3e11340048bbe801708f40058013001a026c00740138016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28172 : (runProg 6 (evenMask 217) (s28172,get4 s28172 0) p28172).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h16 h38 h60 h80 h88 h96 h102 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u17 := (R (R (R (R Z4609 u38 38) u60 60) u102 102) u124 124)
  have u81 := (R (R (R (R Z4610 u38 38) u60 60) u102 102) u124 124)
  have u33 := (R (R (R (R Z4611 u38 38) u60 60) u102 102) u124 124)
  have u97 := (R (R (R (R Z4612 u38 38) u60 60) u102 102) u124 124)
  have u32 := (R (R (R (R (R Z5722 u38 38) u60 60) u96 96) u102 102) u124 124)
  have good : Claims4 f s28172 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3361,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z615,(R (R Z5164 u38 38) u102 102),Z615,Z615⟩,⟨(R u29 Z1470 29),(R (R Z6932 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2411 109)⟩,⟨⟨Z163,Z3618,Z163,Z163⟩,⟨(R Z983 u81 81),(R (R Z5405 u60 60) u124 124),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R (R Z7445 u16 16) u80 80) u104 104),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,(R u49 Z2590 49)⟩,⟨⟨Z331,Z3882,Z331,Z331⟩,⟨Z1148,(R (R Z5673 u38 38) u102 102),Z1148,Z1148⟩,Z2047,(R Z2810 u39 39)⟩,⟨⟨Z509,(R (R Z4963 u60 60) u124 124),Z509,Z509⟩,⟨Z1344,Z6350,Z1344,Z1344⟩,Z2239,Z3037⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3427,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z718 u80 80),(R (R Z5226 u38 38) u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u32 (R u29 Z1503 29) 32),(R (R Z7081 u16 16) u80 80),(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,Z2467⟩,⟨⟨Z185,Z3689,Z185,Z185⟩,⟨(R Z1011 u24 24),Z5472,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1821,(R (R (R Z7462 u16 16) u80 80) u104 104),Z1821,Z1821⟩,(R Z2650 u60 60)⟩,⟨⟨Z357,Z4761,Z357,Z357⟩,⟨(R u88 Z1184 88),(R (R Z5776 u60 60) u124 124),(R u88 Z1184 88),(R u88 Z1184 88)⟩,Z2136,Z2840⟩,⟨⟨Z539,Z5036,Z539,Z539⟩,⟨Z1368,Z6574,Z1368,Z1368⟩,Z2272,(R u126 Z3198 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3489,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z883,Z5292,Z883,Z883⟩,⟨(R u29 Z1565 29),(R (R Z7305 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2515 113)⟩,⟨⟨Z244,Z3767,Z244,Z244⟩,⟨Z1031,(R (R Z5542 u38 38) u102 102),Z1031,Z1031⟩,⟨Z1837,(R (R Z7485 u16 16) u80 80),Z1837,Z1837⟩,(R Z2680 u124 124)⟩,⟨⟨(R u65 Z446 65),(R (R Z4817 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u88 Z1251 88) u96 96),(R (R Z5847 u60 60) u124 124),(R (R u88 Z1251 88) u96 96),(R (R u88 Z1251 88) u96 96)⟩,Z2176,Z2877⟩,⟨⟨Z559,(R (R Z5085 u60 60) u124 124),Z559,Z559⟩,⟨Z1401,(R (R Z6786 u16 16) u80 80),Z1401,Z1401⟩,(R u45 Z2305 45),(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3555,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z932 u81 81),Z5339,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u32 (R (R Z1631 u16 16) u24 24) 32),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u32 (R (R Z1631 u16 16) u24 24) 32),(R u32 (R (R Z1631 u16 16) u24 24) 32)⟩,(R u113 Z2551 113)⟩,⟨⟨(R Z295 u102 102),Z3823,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1114,Z5610,Z1114,Z1114⟩,⟨(R Z1869 u104 104),(R Z7689 u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u126 Z2762 126)⟩,⟨⟨Z491,(R (R Z4875 u38 38) u102 102),Z491,Z491⟩,⟨Z1315,(R (R Z6234 u16 16) u80 80),Z1315,Z1315⟩,Z2199,(R (R Z2967 u60 60) u62 62)⟩,⟨⟨Z585,(R (R Z5124 u60 60) u124 124),Z585,Z585⟩,⟨(R u32 Z1424 32),Z6833,(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u45 Z2336 45),Z3319⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3378,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u45 (R u29 Z634 29) 45),Z5177,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2421 109)⟩,⟨⟨Z167,Z3633,Z167,Z167⟩,⟨(R Z988 u81 81),Z5424,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z7449 u16 16) u80 80),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R u113 Z2604 113)⟩,⟨⟨(R u103 Z335 103),Z3886,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1167,Z5687,Z1167,Z1167⟩,(R (R Z2051 u38 38) u39 39),Z2818⟩,⟨⟨Z515,(R (R Z4982 u38 38) u102 102),Z515,Z515⟩,⟨Z1349,Z6374,Z1349,Z1349⟩,Z2243,Z3043⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3437,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z722,(R (R Z5244 u60 60) u124 124),Z722,Z722⟩,⟨(R u93 Z1531 93),(R (R Z7191 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R (R Z2485 u80 80) u104 104)⟩,⟨⟨Z190,Z3716,Z190,Z190⟩,⟨Z1019,Z5488,Z1019,Z1019⟩,⟨Z1825,(R (R (R Z7466 u16 16) u80 80) u104 104),Z1825,Z1825⟩,(R Z2654 u60 60)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4775 u38 38) u102 102),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u88 Z1230 88),(R (R Z5796 u38 38) u102 102),(R u88 Z1230 88),(R u88 Z1230 88)⟩,Z2156,Z2848⟩,⟨⟨Z544,(R (R Z5055 u60 60) u124 124),Z544,Z544⟩,⟨Z1376,(R (R Z6716 u16 16) u80 80),Z1376,Z1376⟩,Z2279,(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3496,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z906 u17 17),Z5302,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u29 Z1569 29),(R (R Z7400 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2524 49)⟩,⟨⟨Z261,Z3783,Z261,Z261⟩,⟨Z1035,(R (R (R (R Z5556 u38 38) u60 60) u102 102) u124 124),Z1035,Z1035⟩,⟨Z1848,Z7490,Z1848,Z1848⟩,(R u113 Z2713 113)⟩,⟨⟨Z462,(R (R Z4829 u38 38) u102 102),Z462,Z462⟩,⟨(R u29 Z1255 29),(R (R Z5863 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2180,(R Z2887 u104 104)⟩,⟨⟨Z563,(R (R Z5093 u38 38) u102 102),Z563,Z563⟩,⟨Z1406,Z6793,Z1406,Z1406⟩,(R u109 Z2315 109),Z3264⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z941,(R (R Z5360 u60 60) u124 124),Z941,Z941⟩,⟨(R (R Z1735 u33 33) u38 38),(R (R Z7421 u16 16) u80 80),(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,(R u113 Z2555 113)⟩,⟨⟨(R Z299 u102 102),Z3842,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u88 Z1122 88),(R (R Z5619 u38 38) u102 102),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7744 u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2773⟩,⟨⟨Z497,(R (R Z4895 u60 60) u124 124),Z497,Z497⟩,⟨Z1322,(R (R Z6310 u16 16) u80 80),Z1322,Z1322⟩,Z2212,(R u126 Z2979 126)⟩,⟨⟨Z593,Z5131,Z593,Z593⟩,⟨(R Z1437 u60 60),(R Z6848 u104 104),(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u126 (R u109 Z2361 109) 126),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3395,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z5191 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1490 93),(R (R Z6944 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2435⟩,⟨⟨Z177,Z3642,Z177,Z177⟩,⟨Z993,(R (R Z5445 u38 38) u102 102),Z993,Z993⟩,⟨Z1800,(R (R (R Z7453 u16 16) u80 80) u104 104),Z1800,Z1800⟩,(R u113 Z2614 113)⟩,⟨⟨(R u103 Z342 103),Z4741,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u88 Z1175 88),(R (R Z5706 u60 60) u124 124),(R u88 Z1175 88),(R u88 Z1175 88)⟩,(R u45 Z2084 45),(R u103 Z2827 103)⟩,⟨⟨Z521,(R (R Z4999 u60 60) u124 124),Z521,Z521⟩,⟨Z1354,Z6414,Z1354,Z1354⟩,Z2251,(R Z3047 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3455,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z748 u16 16),(R (R Z5268 u38 38) u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z7195 u16 16) u80 80),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u49 Z2491 49)⟩,⟨⟨Z194,Z3735,Z194,Z194⟩,⟨Z1023,(R (R Z5503 u60 60) u124 124),Z1023,Z1023⟩,⟨Z1829,(R (R Z7470 u16 16) u80 80),Z1829,Z1829⟩,Z2667⟩,⟨⟨(R u88 Z385 88),Z4787,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u88 Z1237 88),(R (R (R (R Z5804 u38 38) u60 60) u102 102) u124 124),(R u88 Z1237 88),(R u88 Z1237 88)⟩,Z2164,(R Z2864 u24 24)⟩,⟨⟨Z548,Z5066,Z548,Z548⟩,⟨Z1388,Z6766,Z1388,Z1388⟩,(R Z2289 u124 124),Z3233⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3503,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z922,(R (R Z5318 u38 38) u102 102),Z922,Z922⟩,⟨(R u93 Z1593 93),(R (R Z7404 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2528 49)⟩,⟨⟨Z275,Z3799,Z275,Z275⟩,⟨(R u93 Z1070 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1858,Z7516,Z1858,Z1858⟩,Z2734⟩,⟨⟨Z472,Z4842,Z472,Z472⟩,⟨(R u93 Z1281 93),Z5978,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2185,(R u49 Z2908 49)⟩,⟨⟨Z568,Z5109,Z568,Z568⟩,⟨Z1410,Z6805,Z1410,Z1410⟩,(R u109 Z2321 109),(R u32 Z3284 32)⟩⟩,⟨⟨⟨Z139,Z3591,Z139,Z139⟩,⟨(R Z959 u17 17),Z5378,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1753,(R (R (R Z7436 u16 16) u80 80) u104 104),Z1753,Z1753⟩,Z2575⟩,⟨⟨Z317,Z3855,Z317,Z317⟩,⟨(R u88 Z1132 88),(R (R Z5635 u60 60) u124 124),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u103 Z2021 103),(R Z7770 u104 104),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2787⟩,⟨⟨Z501,Z4911,Z501,Z501⟩,⟨Z1329,(R (R Z6326 u16 16) u80 80),Z1329,Z1329⟩,Z2222,(R Z2996 u124 124)⟩,⟨⟨Z601,Z5150,Z601,Z601⟩,⟨Z1453,(R Z6856 u104 104),Z1453,Z1453⟩,(R u45 Z2383 45),Z3337⟩⟩⟩,⟨⟨⟨⟨Z35,Z3412,Z35,Z35⟩,⟨(R Z694 u16 16),(R (R Z5205 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1496 93),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R Z2458 u16 16)⟩,⟨⟨Z181,Z3649,Z181,Z181⟩,⟨Z1003,Z5453,Z1003,Z1003⟩,⟨(R Z1815 u97 97),(R (R Z7458 u16 16) u80 80),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2626⟩,⟨⟨(R u103 Z346 103),Z4752,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u88 Z1180 88),(R (R (R (R Z5758 u38 38) u60 60) u102 102) u124 124),(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R u109 Z2116 109),Z2831⟩,⟨⟨Z533,(R (R Z5023 u38 38) u102 102),Z533,Z533⟩,⟨Z1358,Z6510,Z1358,Z1358⟩,Z2260,Z3051⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3463,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z772 u80 80),(R (R Z5279 u38 38) u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u32 (R u29 Z1555 29) 32),(R (R Z7296 u16 16) u80 80),(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,(R u113 Z2507 113)⟩,⟨⟨(R u65 Z226 65),Z3762,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1027 88),(R (R Z5523 u38 38) u102 102),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1833,(R (R Z7478 u16 16) u80 80),Z1833,Z1833⟩,(R Z2676 u124 124)⟩,⟨⟨Z429,Z4798,Z429,Z429⟩,⟨(R u88 Z1246 88),(R (R Z5813 u38 38) u102 102),(R u88 Z1246 88),(R u88 Z1246 88)⟩,Z2171,(R u88 Z2870 88)⟩,⟨⟨Z555,Z5078,Z555,Z555⟩,⟨Z1394,(R (R Z6782 u16 16) u80 80),Z1394,Z1394⟩,(R u45 Z2297 45),Z3242⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3528,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z928,Z5328,Z928,Z928⟩,⟨(R u32 (R (R Z1627 u16 16) u24 24) 32),(R (R Z7409 u16 16) u80 80),(R u32 (R (R Z1627 u16 16) u24 24) 32),(R u32 (R (R Z1627 u16 16) u24 24) 32)⟩,(R u49 Z2532 49)⟩,⟨⟨Z285,Z3813,Z285,Z285⟩,⟨(R u93 Z1083 93),(R (R Z5585 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1865 u104 104),Z7587,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R Z2757 u38 38)⟩,⟨⟨Z483,(R (R Z4865 u60 60) u124 124),Z483,Z483⟩,⟨(R u93 Z1293 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2189,(R u113 Z2934 113)⟩,⟨⟨Z575,Z5117,Z575,Z575⟩,⟨(R u32 Z1414 32),Z6811,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R (R u109 Z2328 109) u125 125),(R u126 Z3304 126)⟩⟩,⟨⟨⟨Z150,Z3614,Z150,Z150⟩,⟨Z971,(R (R (R (R Z5387 u38 38) u60 60) u102 102) u124 124),Z971,Z971⟩,⟨(R (R Z1761 u97 97) u102 102),(R (R Z7440 u16 16) u80 80),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,(R u49 Z2579 49)⟩,⟨⟨(R Z325 u39 39),Z3868,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u88 Z1137 88),(R (R Z5663 u38 38) u102 102),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R (R u103 Z2026 103) u104 104),Z7776,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,Z2796⟩,⟨⟨Z505,Z4939,Z505,Z505⟩,⟨Z1336,(R (R Z6341 u16 16) u80 80),Z1336,Z1336⟩,Z2235,(R Z3021 u60 60)⟩,⟨⟨Z611,(R (R Z5158 u38 38) u102 102),Z611,Z611⟩,⟨(R (R Z1464 u96 96) u124 124),(R Z6861 u104 104),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,(R u45 Z2395 45),Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3372,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z616 u80 80),Z5172,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1477 29),(R (R Z6933 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 Z2412 109)⟩,⟨⟨Z164,Z3619,Z164,Z164⟩,⟨(R Z984 u81 81),(R (R Z5412 u60 60) u124 124),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z7446 u16 16) u80 80),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R u49 Z2591 49)⟩,⟨⟨Z332,Z3883,Z332,Z332⟩,⟨Z1160,(R (R Z5674 u38 38) u102 102),Z1160,Z1160⟩,Z2048,(R Z2813 u39 39)⟩,⟨⟨Z510,(R (R Z4976 u60 60) u124 124),Z510,Z510⟩,⟨Z1345,Z6358,Z1345,Z1345⟩,Z2240,Z3038⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3430,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z719 u80 80),Z5231,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z7173 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2473⟩,⟨⟨Z187,Z3690,Z187,Z187⟩,⟨(R u88 Z1016 88),(R (R Z5474 u38 38) u102 102),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1822,(R (R (R Z7463 u16 16) u80 80) u104 104),Z1822,Z1822⟩,Z2651⟩,⟨⟨Z360,(R (R Z4765 u60 60) u124 124),Z360,Z360⟩,⟨Z1193,(R (R Z5780 u60 60) u124 124),Z1193,Z1193⟩,Z2150,Z2841⟩,⟨⟨Z541,(R (R Z5039 u60 60) u124 124),Z541,Z541⟩,⟨Z1369,Z6578,Z1369,Z1369⟩,Z2273,(R u126 Z3199 126)⟩⟩,⟨⟨⟨Z87,Z3491,Z87,Z87⟩,⟨Z894,Z5294,Z894,Z894⟩,⟨(R u29 Z1566 29),(R (R Z7306 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨⟨Z247,Z3769,Z247,Z247⟩,⟨(R u88 Z1032 88),(R (R Z5548 u60 60) u124 124),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1838,(R (R Z7486 u16 16) u80 80),Z1838,Z1838⟩,Z2681⟩,⟨⟨(R u65 Z447 65),Z4819,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u88 Z1252 88) u96 96),(R (R Z5851 u60 60) u124 124),(R (R u88 Z1252 88) u96 96),(R (R u88 Z1252 88) u96 96)⟩,Z2177,(R u88 Z2879 88)⟩,⟨⟨Z560,Z5087,Z560,Z560⟩,⟨Z1402,(R (R Z6787 u16 16) u80 80),Z1402,Z1402⟩,(R u45 Z2312 45),(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3564,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z933 u81 81),Z5345,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u32 (R (R Z1632 u16 16) u24 24) 32),(R (R Z7416 u16 16) u80 80),(R u32 (R (R Z1632 u16 16) u24 24) 32),(R u32 (R (R Z1632 u16 16) u24 24) 32)⟩,(R u113 Z2552 113)⟩,⟨⟨(R Z296 u102 102),Z3826,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1116 u24 24),Z5611,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1870 u104 104),(R Z7697 u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2764⟩,⟨⟨Z492,(R (R Z4886 u60 60) u124 124),Z492,Z492⟩,⟨Z1316,(R (R Z6294 u16 16) u80 80),Z1316,Z1316⟩,Z2208,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨(R Z588 u16 16),Z5126,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u32 Z1425 32),Z6838,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u109 Z2356 109),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3382,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z5180 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1486 93),(R (R Z6939 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 (R u103 Z2422 103) 109)⟩,⟨⟨Z172,Z3635,Z172,Z172⟩,⟨Z989,(R (R Z5428 u60 60) u124 124),Z989,Z989⟩,⟨(R u103 Z1796 103),(R (R Z7450 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2605 113)⟩,⟨⟨(R u103 Z336 103),Z4733,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1169 u24 24),(R (R Z5690 u60 60) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R (R Z2052 u38 38) u39 39),(R u103 Z2819 103)⟩,⟨⟨Z516,(R (R Z4988 u60 60) u124 124),Z516,Z516⟩,⟨Z1350,Z6378,Z1350,Z1350⟩,Z2246,Z3044⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3451,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z724,(R (R Z5249 u38 38) u102 102),Z724,Z724⟩,⟨(R u93 Z1532 93),(R (R Z7192 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R (R Z2486 u80 80) u104 104)⟩,⟨⟨Z191,Z3719,Z191,Z191⟩,⟨(R u88 Z1020 88),(R (R Z5491 u60 60) u124 124),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1826,(R (R (R Z7467 u16 16) u80 80) u104 104),Z1826,Z1826⟩,Z2660⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4781 u60 60) u124 124),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u88 Z1231 88),(R (R Z5798 u38 38) u102 102),(R u88 Z1231 88),(R u88 Z1231 88)⟩,Z2159,Z2852⟩,⟨⟨Z545,Z5058,Z545,Z545⟩,⟨Z1380,(R (R Z6733 u16 16) u80 80),Z1380,Z1380⟩,Z2281,(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z907 u17 17),(R (R Z5307 u60 60) u124 124),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1590 93),(R (R Z7401 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2525 49)⟩,⟨⟨Z264,Z3793,Z264,Z264⟩,⟨Z1039,Z5566,Z1039,Z1039⟩,⟨Z1852,Z7494,Z1852,Z1852⟩,(R u113 Z2714 113)⟩,⟨⟨Z465,Z4831,Z465,Z465⟩,⟨(R u29 Z1260 29),(R (R Z5870 u60 60) u124 124),(R u29 Z1260 29),(R u29 Z1260 29)⟩,Z2182,Z2893⟩,⟨⟨Z564,(R (R Z5099 u60 60) u124 124),Z564,Z564⟩,⟨Z1407,Z6795,Z1407,Z1407⟩,(R u109 Z2317 109),Z3272⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3581,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z942,(R (R Z5373 u38 38) u102 102),Z942,Z942⟩,⟨(R Z1736 u33 33),(R (R Z7422 u16 16) u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 Z2556 113)⟩,⟨⟨Z300,Z3847,Z300,Z300⟩,⟨(R u88 Z1124 88),(R (R Z5621 u38 38) u102 102),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u103 Z2015 103),(R Z7745 u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u126 Z2775 126)⟩,⟨⟨Z498,(R (R Z4898 u60 60) u124 124),Z498,Z498⟩,⟨Z1323,(R (R Z6314 u16 16) u80 80),Z1323,Z1323⟩,Z2217,(R u126 Z2989 126)⟩,⟨⟨Z595,(R (R Z5135 u60 60) u124 124),Z595,Z595⟩,⟨Z1441,Z6849,Z1441,Z1441⟩,(R u109 Z2362 109),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3397,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z5193,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1491 93),(R (R Z6945 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2440⟩,⟨⟨Z178,Z3644,Z178,Z178⟩,⟨Z997,Z5447,Z997,Z997⟩,⟨(R u103 Z1808 103),(R (R Z7454 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2615 113)⟩,⟨⟨Z343,Z4744,Z343,Z343⟩,⟨(R u88 Z1177 88),(R (R Z5754 u38 38) u102 102),(R u88 Z1177 88),(R u88 Z1177 88)⟩,(R u45 Z2096 45),Z2828⟩,⟨⟨Z522,(R (R Z5012 u38 38) u102 102),Z522,Z522⟩,⟨Z1355,Z6422,Z1355,Z1355⟩,Z2253,(R Z3048 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3456,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z767,Z5270,Z767,Z767⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z7196 u16 16) u80 80),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u49 Z2496 49)⟩,⟨⟨(R u1 Z195 1),Z3756,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1024,(R (R Z5507 u60 60) u124 124),Z1024,Z1024⟩,⟨Z1830,(R (R Z7472 u16 16) u80 80),Z1830,Z1830⟩,Z2670⟩,⟨⟨(R u88 Z391 88),Z4789,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u88 Z1239 88),(R (R Z5806 u38 38) u102 102),(R u88 Z1239 88),(R u88 Z1239 88)⟩,Z2165,(R Z2866 u24 24)⟩,⟨⟨Z550,(R (R Z5070 u60 60) u124 124),Z550,Z550⟩,⟨Z1391,Z6770,Z1391,Z1391⟩,(R Z2291 u124 124),Z3234⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3505,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z923,Z5321,Z923,Z923⟩,⟨(R u93 Z1594 93),(R (R Z7405 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2529 49)⟩,⟨⟨Z276,Z3800,Z276,Z276⟩,⟨(R u93 Z1076 93),Z5576,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1859,Z7521,Z1859,Z1859⟩,Z2738⟩,⟨⟨Z475,(R (R Z4846 u60 60) u124 124),Z475,Z475⟩,⟨(R u93 Z1286 93),Z5986,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2186,(R u113 Z2921 113)⟩,⟨⟨Z569,(R (R Z5112 u60 60) u124 124),Z569,Z569⟩,⟨Z1411,Z6807,Z1411,Z1411⟩,(R u109 Z2322 109),(R u126 Z3292 126)⟩⟩,⟨⟨⟨Z141,Z3594,Z141,Z141⟩,⟨(R Z960 u17 17),(R (R Z5379 u60 60) u124 124),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1754,(R (R Z7437 u16 16) u80 80),Z1754,Z1754⟩,(R u49 Z2576 49)⟩,⟨⟨(R Z322 u39 39),Z3857,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u88 Z1133 88),(R (R Z5640 u60 60) u124 124),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u103 Z2022 103),(R Z7772 u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2789⟩,⟨⟨Z502,(R (R Z4912 u38 38) u102 102),Z502,Z502⟩,⟨Z1330,(R (R Z6330 u16 16) u80 80),Z1330,Z1330⟩,Z2223,Z2999⟩,⟨⟨Z605,Z5153,Z605,Z605⟩,⟨(R (R Z1461 u96 96) u124 124),(R Z6857 u104 104),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,(R u45 Z2385 45),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3417,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z695 u16 16),Z5207,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z7075 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R Z2459 u16 16)⟩,⟨⟨Z182,Z3651,Z182,Z182⟩,⟨Z1004,(R (R Z5464 u38 38) u102 102),Z1004,Z1004⟩,⟨Z1818,(R (R Z7459 u16 16) u80 80),Z1818,Z1818⟩,Z2628⟩,⟨⟨Z347,Z4755,Z347,Z347⟩,⟨(R u88 Z1181 88),(R (R Z5760 u38 38) u102 102),(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R u109 Z2121 109),(R u103 Z2832 103)⟩,⟨⟨Z535,(R (R Z5025 u38 38) u102 102),Z535,Z535⟩,⟨Z1359,Z6534,Z1359,Z1359⟩,(R Z2266 u60 60),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3464,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z773 u80 80),(R (R Z5281 u38 38) u102 102),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u32 (R u29 Z1556 29) 32),(R (R Z7298 u16 16) u80 80),(R u32 (R u29 Z1556 29) 32),(R u32 (R u29 Z1556 29) 32)⟩,(R u113 Z2508 113)⟩,⟨⟨(R u65 Z227 65),Z3763,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1028 88),Z5526,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1834,(R (R Z7481 u16 16) u80 80),Z1834,Z1834⟩,Z2677⟩,⟨⟨(R u65 Z434 65),(R (R Z4804 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u88 Z1248 88) u96 96),(R (R (R (R Z5815 u38 38) u60 60) u102 102) u124 124),(R (R u88 Z1248 88) u96 96),(R (R u88 Z1248 88) u96 96)⟩,Z2173,Z2871⟩,⟨⟨Z556,(R (R Z5079 u38 38) u102 102),Z556,Z556⟩,⟨Z1395,(R (R Z6783 u16 16) u80 80),Z1395,Z1395⟩,(R u45 Z2298 45),Z3244⟩⟩,⟨⟨⟨Z113,Z3531,Z113,Z113⟩,⟨Z929,Z5330,Z929,Z929⟩,⟨(R u32 (R Z1628 u24 24) 32),(R (R Z7410 u16 16) u80 80),(R u32 (R Z1628 u24 24) 32),(R u32 (R Z1628 u24 24) 32)⟩,Z2548⟩,⟨⟨Z287,Z3816,Z287,Z287⟩,⟨(R u93 Z1088 93),Z5594,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1866 u104 104),(R Z7589 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R (R Z2758 u38 38) u62 62)⟩,⟨⟨Z486,(R (R Z4869 u38 38) u102 102),Z486,Z486⟩,⟨(R Z1304 u81 81),Z6178,(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2192,(R u113 Z2939 113)⟩,⟨⟨Z579,(R (R Z5118 u38 38) u102 102),Z579,Z579⟩,⟨Z1416,Z6812,Z1416,Z1416⟩,Z2329,(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨⟨Z159,Z3615,Z159,Z159⟩,⟨Z979,Z5397,Z979,Z979⟩,⟨(R Z1762 u97 97),(R (R Z7442 u16 16) u80 80),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u49 Z2587 49)⟩,⟨⟨Z328,Z3875,Z328,Z328⟩,⟨Z1138,Z5665,Z1138,Z1138⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z7797 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,Z2802⟩,⟨⟨Z506,Z4942,Z506,Z506⟩,⟨Z1337,(R (R Z6342 u16 16) u80 80),Z1337,Z1337⟩,Z2236,(R Z3022 u60 60)⟩,⟨⟨(R Z612 u80 80),(R (R Z5159 u38 38) u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1465 u96 96) u124 124),Z6863,(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,(R u45 Z2398 45),Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3373,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z617 u80 80),Z5174,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1483 29),(R (R Z6935 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 (R u103 Z2419 103) 109)⟩,⟨⟨Z165,Z3620,Z165,Z165⟩,⟨(R Z985 u81 81),(R (R Z5416 u60 60) u124 124),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z7447 u16 16) u80 80),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u113 Z2602 113)⟩,⟨⟨(R u103 Z333 103),Z3884,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1161,(R (R (R (R Z5677 u38 38) u60 60) u102 102) u124 124),Z1161,Z1161⟩,Z2049,Z2815⟩,⟨⟨Z511,Z4978,Z511,Z511⟩,⟨Z1347,Z6362,Z1347,Z1347⟩,Z2241,Z3041⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3433,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z720 u80 80),(R (R Z5232 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z7188 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R (R Z2483 u80 80) u104 104)⟩,⟨⟨Z188,Z3691,Z188,Z188⟩,⟨Z1017,(R (R (R (R Z5478 u38 38) u60 60) u102 102) u124 124),Z1017,Z1017⟩,⟨Z1823,(R (R (R Z7464 u16 16) u80 80) u104 104),Z1823,Z1823⟩,(R Z2652 u60 60)⟩,⟨⟨Z366,Z4768,Z366,Z366⟩,⟨Z1200,(R (R Z5783 u60 60) u124 124),Z1200,Z1200⟩,Z2151,Z2843⟩,⟨⟨Z542,(R (R Z5044 u60 60) u124 124),Z542,Z542⟩,⟨Z1370,Z6630,Z1370,Z1370⟩,Z2275,(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨⟨Z88,Z3493,Z88,Z88⟩,⟨Z901,(R (R Z5295 u60 60) u124 124),Z901,Z901⟩,⟨(R u29 Z1567 29),Z7323,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2522⟩,⟨⟨Z249,Z3773,Z249,Z249⟩,⟨(R u88 Z1033 88),(R (R Z5552 u38 38) u102 102),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1846,(R (R Z7487 u16 16) u80 80),Z1846,Z1846⟩,(R u49 Z2682 49)⟩,⟨⟨Z455,(R (R Z4823 u60 60) u124 124),Z455,Z455⟩,⟨(R (R u88 Z1253 88) u96 96),(R (R Z5857 u60 60) u124 124),(R (R u88 Z1253 88) u96 96),(R (R u88 Z1253 88) u96 96)⟩,Z2178,(R u88 Z2881 88)⟩,⟨⟨Z561,Z5089,Z561,Z561⟩,⟨Z1403,(R (R Z6791 u16 16) u80 80),Z1403,Z1403⟩,(R u109 Z2313 109),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3572,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z934 u81 81),(R (R Z5349 u60 60) u124 124),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1733 u33 33) u38 38),(R (R Z7417 u16 16) u80 80),(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,(R u113 Z2553 113)⟩,⟨⟨(R Z297 u102 102),Z3829,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1117 u24 24),(R (R Z5614 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R (R Z1894 u33 33) u38 38) u39 39),(R Z7706 u104 104),(R (R (R Z1894 u33 33) u38 38) u39 39),(R (R (R Z1894 u33 33) u38 38) u39 39)⟩,(R u126 Z2769 126)⟩,⟨⟨Z495,Z4888,Z495,Z495⟩,⟨Z1317,(R (R Z6298 u16 16) u80 80),Z1317,Z1317⟩,Z2209,(R Z2970 u60 60)⟩,⟨⟨(R Z590 u16 16),Z5128,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1427,(R Z6840 u104 104),Z1427,Z1427⟩,(R u126 (R u109 Z2358 109) 126),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3385,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z638 29) 45),Z5182,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1487 93),(R (R Z6940 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 (R u103 Z2423 103) 109)⟩,⟨⟨Z173,Z3639,Z173,Z173⟩,⟨Z991,(R (R Z5434 u38 38) u102 102),Z991,Z991⟩,⟨(R u103 Z1797 103),(R (R Z7451 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u113 Z2612 113)⟩,⟨⟨Z340,Z4737,Z340,Z340⟩,⟨(R Z1170 u24 24),(R (R Z5699 u60 60) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R (R Z2053 u38 38) u39 39),(R u103 Z2821 103)⟩,⟨⟨Z518,Z4992,Z518,Z518⟩,⟨Z1352,Z6406,Z1352,Z1352⟩,Z2247,Z3045⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3452,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z745 u16 16),(R (R Z5255 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z7193 u16 16) u80 80),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R (R Z2487 u80 80) u104 104)⟩,⟨⟨Z192,Z3722,Z192,Z192⟩,⟨(R u88 Z1021 88),Z5493,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1827,(R (R Z7468 u16 16) u80 80),Z1827,Z1827⟩,Z2664⟩,⟨⟨Z380,Z4783,Z380,Z380⟩,⟨(R u88 Z1233 88),(R (R (R (R Z5799 u38 38) u60 60) u102 102) u124 124),(R u88 Z1233 88),(R u88 Z1233 88)⟩,Z2160,Z2854⟩,⟨⟨Z546,Z5060,Z546,Z546⟩,⟨Z1381,(R (R Z6749 u16 16) u80 80),Z1381,Z1381⟩,Z2283,(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3500,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z908 u17 17),(R (R Z5311 u60 60) u124 124),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1591 93),(R (R Z7402 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2526 49)⟩,⟨⟨(R Z269 u38 38),Z3794,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1042,(R (R Z5569 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1853,Z7495,Z1853,Z1853⟩,(R u113 Z2719 113)⟩,⟨⟨Z466,(R (R Z4835 u60 60) u124 124),Z466,Z466⟩,⟨(R u29 Z1261 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1261 29),(R u29 Z1261 29)⟩,Z2183,(R u49 Z2895 49)⟩,⟨⟨Z565,Z5101,Z565,Z565⟩,⟨Z1408,Z6799,Z1408,Z1408⟩,(R u109 Z2318 109),(R u32 Z3273 32)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3582,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z957 u17 17),Z5375,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R Z1737 u33 33) u38 38),(R (R Z7434 u16 16) u80 80),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,(R u113 Z2557 113)⟩,⟨⟨Z308,Z3850,Z308,Z308⟩,⟨(R u88 Z1125 88),(R (R (R (R Z5622 u38 38) u60 60) u102 102) u124 124),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u103 Z2016 103),(R Z7746 u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u126 Z2778 126)⟩,⟨⟨Z499,(R (R Z4902 u60 60) u124 124),Z499,Z499⟩,⟨Z1325,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1325,Z1325⟩,Z2219,(R u126 Z2990 126)⟩,⟨⟨Z599,Z5137,Z599,Z599⟩,⟨Z1442,Z6850,Z1442,Z1442⟩,(R u126 (R u109 Z2365 109) 126),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3399,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z5198,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),(R (R Z7053 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2452⟩,⟨⟨Z179,Z3645,Z179,Z179⟩,⟨Z998,Z5448,Z998,Z998⟩,⟨(R u103 Z1809 103),(R (R Z7455 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u103 Z344 103),Z4745,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u88 Z1178 88),(R (R Z5755 u38 38) u102 102),(R u88 Z1178 88),(R u88 Z1178 88)⟩,(R u109 Z2110 109),(R u103 Z2829 103)⟩,⟨⟨Z524,Z5014,Z524,Z524⟩,⟨Z1356,Z6426,Z1356,Z1356⟩,Z2255,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z768,(R (R Z5274 u60 60) u124 124),Z768,Z768⟩,⟨Z1553,(R (R Z7200 u16 16) u80 80),Z1553,Z1553⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨⟨Z218,Z3758,Z218,Z218⟩,⟨Z1025,(R (R Z5512 u38 38) u102 102),Z1025,Z1025⟩,⟨Z1831,(R (R Z7473 u16 16) u80 80),Z1831,Z1831⟩,Z2673⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4790 u38 38) u102 102),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u88 Z1240 88),(R (R (R (R Z5808 u38 38) u60 60) u102 102) u124 124),(R u88 Z1240 88),(R u88 Z1240 88)⟩,Z2166,Z2867⟩,⟨⟨Z551,Z5075,Z551,Z551⟩,⟨Z1392,(R (R Z6779 u16 16) u80 80),Z1392,Z1392⟩,(R Z2292 u124 124),Z3235⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3506,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z926,(R (R Z5324 u60 60) u124 124),Z926,Z926⟩,⟨(R u93 Z1595 93),(R (R Z7406 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2530 49)⟩,⟨⟨Z281,Z3810,Z281,Z281⟩,⟨(R u93 Z1077 93),(R (R Z5578 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1860,Z7546,Z1860,Z1860⟩,(R (R Z2755 u38 38) u62 62)⟩,⟨⟨Z476,(R (R Z4859 u38 38) u102 102),Z476,Z476⟩,⟨(R u93 Z1287 93),Z6006,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2187,(R u113 Z2927 113)⟩,⟨⟨Z573,Z5114,Z573,Z573⟩,⟨Z1412,Z6809,Z1412,Z1412⟩,(R u109 Z2324 109),(R u126 Z3293 126)⟩⟩,⟨⟨⟨Z147,Z3596,Z147,Z147⟩,⟨(R Z962 u17 17),Z5381,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R (R Z1759 u97 97) u102 102),(R (R Z7438 u16 16) u80 80),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,(R u49 Z2577 49)⟩,⟨⟨(R Z323 u39 39),Z3861,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u88 Z1134 88),(R (R Z5647 u60 60) u124 124),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z7773 u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,Z2791⟩,⟨⟨Z503,(R (R Z4918 u60 60) u124 124),Z503,Z503⟩,⟨Z1333,(R (R Z6334 u16 16) u80 80),Z1333,Z1333⟩,Z2224,Z3011⟩,⟨⟨Z606,(R (R Z5154 u60 60) u124 124),Z606,Z606⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z6859 u104 104),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,(R u45 Z2386 45),Z3347⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3422,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z714,(R (R Z5213 u38 38) u102 102),Z714,Z714⟩,⟨(R u32 (R u29 Z1501 29) 32),(R (R Z7076 u16 16) u80 80),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,(R Z2460 u16 16)⟩,⟨⟨Z183,Z3665,Z183,Z183⟩,⟨Z1005,Z5466,Z1005,Z1005⟩,⟨Z1819,(R (R Z7460 u16 16) u80 80),Z1819,Z1819⟩,Z2647⟩,⟨⟨Z353,Z4756,Z353,Z353⟩,⟨(R u88 Z1182 88),Z5770,(R u88 Z1182 88),(R u88 Z1182 88)⟩,(R u109 Z2122 109),(R u103 Z2833 103)⟩,⟨⟨Z536,(R (R (R (R Z5026 u38 38) u60 60) u102 102) u124 124),Z536,Z536⟩,⟨Z1360,Z6542,Z1360,Z1360⟩,Z2269,(R u126 Z3195 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3465,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z774 u80 80),(R (R (R (R Z5282 u38 38) u60 60) u102 102) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u32 (R u29 Z1557 29) 32),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,(R u113 Z2511 113)⟩,⟨⟨(R u65 Z232 65),Z3764,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1029,(R (R Z5529 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1835,(R (R Z7482 u16 16) u80 80),Z1835,Z1835⟩,(R Z2678 u124 124)⟩,⟨⟨(R u65 Z440 65),Z4806,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u88 Z1249 88) u96 96),(R (R Z5840 u60 60) u124 124),(R (R u88 Z1249 88) u96 96),(R (R u88 Z1249 88) u96 96)⟩,Z2174,(R u88 Z2873 88)⟩,⟨⟨Z557,Z5081,Z557,Z557⟩,⟨Z1396,(R (R Z6784 u16 16) u80 80),Z1396,Z1396⟩,(R u45 Z2299 45),Z3246⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3536,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z930 u81 81),Z5334,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u32 (R Z1629 u16 16) 32),(R (R Z7412 u16 16) u80 80),(R u32 (R Z1629 u16 16) 32),(R u32 (R Z1629 u16 16) 32)⟩,(R u113 Z2549 113)⟩,⟨⟨Z290,Z3818,Z290,Z290⟩,⟨(R Z1091 u81 81),(R (R Z5595 u60 60) u124 124),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1867 u104 104),(R Z7597 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R (R Z2759 u38 38) u62 62)⟩,⟨⟨Z488,(R (R Z4872 u38 38) u102 102),Z488,Z488⟩,⟨Z1307,Z6182,Z1307,Z1307⟩,Z2197,(R Z2942 u125 125)⟩,⟨⟨Z580,Z5120,Z580,Z580⟩,⟨(R u32 Z1418 32),Z6817,(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u45 Z2330 45),Z3317⟩⟩,⟨⟨⟨Z161,Z3616,Z161,Z161⟩,⟨Z980,(R (R Z5400 u60 60) u124 124),Z980,Z980⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z7443 u16 16) u80 80),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,(R u49 Z2588 49)⟩,⟨⟨Z329,Z3880,Z329,Z329⟩,⟨Z1140,Z5668,Z1140,Z1140⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z7798 u104 104),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,Z2805⟩,⟨⟨Z507,(R (R Z4949 u60 60) u124 124),Z507,Z507⟩,⟨Z1341,(R (R Z6343 u16 16) u80 80),Z1341,Z1341⟩,Z2237,(R Z3023 u60 60)⟩,⟨⟨(R Z613 u80 80),(R (R Z5161 u38 38) u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1468 29),(R (R Z6886 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2409 109),Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3375,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z5175 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1484 93),(R (R Z6937 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2420 109)⟩,⟨⟨Z166,Z3632,Z166,Z166⟩,⟨(R Z986 u81 81),(R (R Z5422 u38 38) u102 102),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1789 u33 33),(R (R Z7448 u16 16) u80 80),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2603 113)⟩,⟨⟨Z334,Z3885,Z334,Z334⟩,⟨Z1166,(R (R Z5679 u38 38) u102 102),Z1166,Z1166⟩,Z2050,(R u103 Z2816 103)⟩,⟨⟨Z512,Z4981,Z512,Z512⟩,⟨Z1348,Z6366,Z1348,Z1348⟩,Z2242,Z3042⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3434,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z721 u80 80),(R (R Z5238 u38 38) u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z7189 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R Z2484 u80 80)⟩,⟨⟨Z189,Z3708,Z189,Z189⟩,⟨Z1018,(R (R Z5480 u38 38) u102 102),Z1018,Z1018⟩,⟨Z1824,(R (R (R Z7465 u16 16) u80 80) u104 104),Z1824,Z1824⟩,(R Z2653 u60 60)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4771,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u88 Z1228 88),(R (R Z5787 u60 60) u124 124),(R u88 Z1228 88),(R u88 Z1228 88)⟩,Z2152,Z2846⟩,⟨⟨Z543,(R (R Z5051 u60 60) u124 124),Z543,Z543⟩,⟨Z1375,Z6670,Z1375,Z1375⟩,Z2277,(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3495,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z904 u17 17),(R (R Z5300 u60 60) u124 124),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u29 Z1568 29),(R (R Z7398 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2523 49)⟩,⟨⟨Z255,Z3774,Z255,Z255⟩,⟨(R u88 Z1034 88),(R (R Z5553 u38 38) u102 102),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1847,(R (R Z7488 u16 16) u80 80),Z1847,Z1847⟩,(R u113 Z2708 113)⟩,⟨⟨Z459,Z4826,Z459,Z459⟩,⟨Z1254,(R (R Z5861 u60 60) u124 124),Z1254,Z1254⟩,Z2179,(R u88 Z2884 88)⟩,⟨⟨Z562,Z5090,Z562,Z562⟩,⟨Z1404,(R (R Z6792 u16 16) u80 80),Z1404,Z1404⟩,(R u109 Z2314 109),(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3574,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z936,Z5353,Z936,Z936⟩,⟨(R (R Z1734 u33 33) u38 38),(R (R Z7420 u16 16) u80 80),(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,(R u113 Z2554 113)⟩,⟨⟨(R Z298 u102 102),Z3830,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1119 u24 24),(R (R Z5618 u38 38) u102 102),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7738,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u126 Z2771 126)⟩,⟨⟨Z496,(R (R Z4891 u60 60) u124 124),Z496,Z496⟩,⟨Z1321,(R (R Z6306 u16 16) u80 80),Z1321,Z1321⟩,Z2211,(R u126 Z2978 126)⟩,⟨⟨(R Z591 u16 16),(R (R Z5129 u38 38) u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u32 Z1430 32),Z6845,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u109 Z2359 109),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3393,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z5187 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1489 93),(R (R Z6941 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2424 109)⟩,⟨⟨Z176,Z3641,Z176,Z176⟩,⟨Z992,(R (R Z5440 u60 60) u124 124),Z992,Z992⟩,⟨(R u103 Z1798 103),(R (R Z7452 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u113 Z2613 113)⟩,⟨⟨(R u103 Z341 103),Z4738,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1172 u24 24),(R (R Z5702 u60 60) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R Z2055 u39 39),Z2822⟩,⟨⟨Z519,(R (R Z4993 u38 38) u102 102),Z519,Z519⟩,⟨Z1353,Z6410,Z1353,Z1353⟩,Z2249,(R Z3046 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3454,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z747 u16 16),Z5257,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1534 93),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2490 49)⟩,⟨⟨Z193,Z3725,Z193,Z193⟩,⟨(R u88 Z1022 88),(R (R Z5496 u60 60) u124 124),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1828,(R (R Z7469 u16 16) u80 80),Z1828,Z1828⟩,Z2666⟩,⟨⟨(R u88 Z382 88),Z4786,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u88 Z1234 88),(R (R Z5801 u38 38) u102 102),(R u88 Z1234 88),(R u88 Z1234 88)⟩,Z2162,Z2857⟩,⟨⟨Z547,(R (R Z5064 u38 38) u102 102),Z547,Z547⟩,⟨Z1383,(R (R Z6764 u16 16) u80 80),Z1383,Z1383⟩,Z2286,Z3211⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3501,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z920,Z5315,Z920,Z920⟩,⟨(R u93 Z1592 93),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2527 49)⟩,⟨⟨(R Z270 u38 38),Z3795,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u29 Z1044 29),Z5571,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1854,Z7500,Z1854,Z1854⟩,(R Z2731 u125 125)⟩,⟨⟨Z471,(R (R Z4840 u38 38) u102 102),Z471,Z471⟩,⟨(R Z1278 u17 17),Z5974,(R Z1278 u17 17),(R Z1278 u17 17)⟩,Z2184,(R u49 Z2902 49)⟩,⟨⟨Z567,(R (R Z5106 u38 38) u102 102),Z567,Z567⟩,⟨Z1409,Z6800,Z1409,Z1409⟩,(R u109 Z2319 109),(R u32 Z3274 32)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z958 u17 17),Z5376,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1752,(R (R Z7435 u16 16) u80 80),Z1752,Z1752⟩,(R u113 Z2558 113)⟩,⟨⟨Z314,Z3854,Z314,Z314⟩,⟨Z1127,(R (R Z5624 u38 38) u102 102),Z1127,Z1127⟩,⟨(R u103 Z2019 103),(R Z7769 u104 104),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R Z2783 u102 102)⟩,⟨⟨Z500,Z4907,Z500,Z500⟩,⟨Z1327,(R (R Z6322 u16 16) u80 80),Z1327,Z1327⟩,Z2220,(R u126 Z2991 126)⟩,⟨⟨Z600,(R (R Z5148 u38 38) u102 102),Z600,Z600⟩,⟨Z1447,Z6853,Z1447,Z1447⟩,Z2382,Z3335⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3403,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z671,(R (R Z5199 u38 38) u102 102),Z671,Z671⟩,⟨(R u93 Z1494 93),(R (R Z7071 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R Z2457 u16 16)⟩,⟨⟨Z180,Z3647,Z180,Z180⟩,⟨Z999,(R (R Z5451 u60 60) u124 124),Z999,Z999⟩,⟨(R u103 Z1810 103),(R (R Z7457 u16 16) u80 80),(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u103 Z345 103),(R (R Z4748 u60 60) u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u88 Z1179 88),(R (R Z5757 u38 38) u102 102),(R u88 Z1179 88),(R u88 Z1179 88)⟩,(R u109 Z2115 109),(R u103 Z2830 103)⟩,⟨⟨Z531,(R (R Z5018 u60 60) u124 124),Z531,Z531⟩,⟨Z1357,Z6446,Z1357,Z1357⟩,Z2257,(R Z3050 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3462,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z771 u80 80),(R (R Z5278 u38 38) u102 102),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u32 (R u29 Z1554 29) 32),(R (R Z7201 u16 16) u80 80),(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,(R u113 Z2506 113)⟩,⟨⟨(R u65 Z221 65),Z3759,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1026 88),(R (R Z5518 u60 60) u124 124),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1832,(R (R Z7477 u16 16) u80 80),Z1832,Z1832⟩,(R Z2675 u124 124)⟩,⟨⟨(R u1 Z408 1),Z4794,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u88 Z1243 88),(R (R (R (R Z5811 u38 38) u60 60) u102 102) u124 124),(R u88 Z1243 88),(R u88 Z1243 88)⟩,Z2170,Z2868⟩,⟨⟨Z554,Z5076,Z554,Z554⟩,⟨Z1393,(R (R Z6780 u16 16) u80 80),Z1393,Z1393⟩,(R Z2294 u124 124),Z3237⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3512,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z927,Z5326,Z927,Z927⟩,⟨(R Z1604 u96 96),(R (R Z7408 u16 16) u80 80),(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R u49 Z2531 49)⟩,⟨⟨Z284,Z3811,Z284,Z284⟩,⟨(R u93 Z1082 93),(R (R Z5581 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1864,Z7582,Z1864,Z1864⟩,(R Z2756 u62 62)⟩,⟨⟨Z478,Z4861,Z478,Z478⟩,⟨(R u93 Z1292 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2188,(R u113 Z2928 113)⟩,⟨⟨Z574,Z5115,Z574,Z574⟩,⟨Z1413,(R Z6810 u104 104),Z1413,Z1413⟩,(R u109 Z2326 109),Z3298⟩⟩,⟨⟨⟨Z148,Z3613,Z148,Z148⟩,⟨Z967,(R (R Z5384 u38 38) u102 102),Z967,Z967⟩,⟨(R (R Z1760 u97 97) u102 102),(R (R Z7439 u16 16) u80 80),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,(R u49 Z2578 49)⟩,⟨⟨(R Z324 u39 39),Z3866,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u88 Z1135 88),(R (R Z5651 u60 60) u124 124),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z7774 u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,Z2792⟩,⟨⟨Z504,(R (R Z4934 u60 60) u124 124),Z504,Z504⟩,⟨Z1335,(R (R Z6338 u16 16) u80 80),Z1335,Z1335⟩,Z2225,Z3018⟩,⟨⟨Z607,Z5156,Z607,Z607⟩,⟨(R Z1463 u124 124),(R Z6860 u104 104),(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u45 Z2394 45),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3424,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z715,(R (R Z5219 u60 60) u124 124),Z715,Z715⟩,⟨(R u32 (R u29 Z1502 29) 32),(R (R Z7080 u16 16) u80 80),(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,(R Z2461 u16 16)⟩,⟨⟨Z184,Z3668,Z184,Z184⟩,⟨Z1009,Z5467,Z1009,Z1009⟩,⟨Z1820,(R (R (R Z7461 u16 16) u80 80) u104 104),Z1820,Z1820⟩,(R Z2649 u60 60)⟩,⟨⟨Z354,(R (R Z4759 u38 38) u102 102),Z354,Z354⟩,⟨(R u88 Z1183 88),(R (R Z5771 u60 60) u124 124),(R u88 Z1183 88),(R u88 Z1183 88)⟩,(R Z2133 u97 97),Z2835⟩,⟨⟨Z537,(R (R Z5028 u38 38) u102 102),Z537,Z537⟩,⟨Z1362,Z6546,Z1362,Z1362⟩,Z2270,(R u126 Z3196 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3488,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z776,(R (R Z5284 u38 38) u102 102),Z776,Z776⟩,⟨(R u29 Z1564 29),(R (R Z7300 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2512 113)⟩,⟨⟨(R u65 Z233 65),Z3765,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1030,Z5531,Z1030,Z1030⟩,⟨Z1836,(R (R Z7484 u16 16) u80 80),Z1836,Z1836⟩,(R Z2679 u124 124)⟩,⟨⟨(R u65 Z441 65),(R (R Z4810 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u88 Z1250 88),Z5842,(R u88 Z1250 88),(R u88 Z1250 88)⟩,Z2175,(R u88 Z2875 88)⟩,⟨⟨Z558,Z5082,Z558,Z558⟩,⟨Z1400,(R (R (R Z6785 u16 16) u80 80) u104 104),Z1400,Z1400⟩,(R u45 Z2304 45),(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3540,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z931 u81 81),(R (R Z5337 u60 60) u124 124),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u32 (R (R Z1630 u16 16) u24 24) 32),(R (R Z7413 u16 16) u80 80),(R u32 (R (R Z1630 u16 16) u24 24) 32),(R u32 (R (R Z1630 u16 16) u24 24) 32)⟩,(R u113 Z2550 113)⟩,⟨⟨Z294,Z3821,Z294,Z294⟩,⟨Z1095,(R (R Z5608 u38 38) u102 102),Z1095,Z1095⟩,⟨Z1868,Z7612,Z1868,Z1868⟩,(R (R Z2760 u38 38) u62 62)⟩,⟨⟨Z489,(R (R (R (R Z4873 u38 38) u60 60) u102 102) u124 124),Z489,Z489⟩,⟨Z1309,Z6210,Z1309,Z1309⟩,Z2198,Z2946⟩,⟨⟨Z581,Z5121,Z581,Z581⟩,⟨(R u32 Z1419 32),(R Z6831 u104 104),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u45 Z2333 45),Z3318⟩⟩,⟨⟨⟨Z162,Z3617,Z162,Z162⟩,⟨Z982,Z5403,Z982,Z982⟩,⟨Z1765,(R (R Z7444 u16 16) u80 80),Z1765,Z1765⟩,(R u49 Z2589 49)⟩,⟨⟨(R u103 Z330 103),Z3881,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1146,(R (R Z5669 u60 60) u124 124),Z1146,Z1146⟩,⟨(R u103 Z2029 103),(R Z7799 u104 104),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R Z2808 u39 39)⟩,⟨⟨Z508,Z4952,Z508,Z508⟩,⟨Z1343,(R (R Z6346 u16 16) u80 80),Z1343,Z1343⟩,Z2238,(R Z3024 u60 60)⟩,⟨⟨(R Z614 u80 80),(R (R (R (R Z5162 u38 38) u60 60) u102 102) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1469 29),(R (R Z6902 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u109 (R u103 Z2410 103) 109),Z3359⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28172 ok28172)
