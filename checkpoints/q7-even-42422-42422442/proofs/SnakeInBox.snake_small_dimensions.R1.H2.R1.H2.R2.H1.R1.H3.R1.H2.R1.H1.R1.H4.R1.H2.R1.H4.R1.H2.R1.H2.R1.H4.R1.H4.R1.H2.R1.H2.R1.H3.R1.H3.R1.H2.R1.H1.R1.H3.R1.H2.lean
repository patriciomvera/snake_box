import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s16568 : Store4 := (node (node (node (node (node (node (lf 17314234378) (lf 891809493645049904) (lf 17314234378) (lf 17314234378)) (lf 466997) (lf 136905372803301) (lf 3277173)) (node (node (lf 116560313360530) (lf 1130533263338471512) (lf 116560313360530) (lf 116560313360530)) (lf 1613893) (lf 7584161841) (lf 136353669906516)) (node (node (lf 401447) (lf 6494001601647080685604) (lf 401447) (lf 401447)) (lf 64327403610133) (lf 1117028512710705334) (lf 131955623329876)) (node (lf 7583703085) (lf 1024093) (lf 3195149) (lf 1130504671472320532))) (node (node (node (lf 11208351879) (lf 1130511270958104632) (lf 11208351879) (lf 11208351879)) (lf 1548467) (lf 59930564993069) (lf 105564659515436)) (node (node (lf 963870386419851410) (lf 1099009161364930670) (lf 963870386419851410) (lf 963870386419851410)) (lf 126458200121478) (lf 1085497268139327664) (lf 131951999451166)) (node (node (lf 15772000427) (lf 9002947946860493013028) (lf 15772000427) (lf 15772000427)) (lf 135804250415303) (lf 8121032761) (lf 9150548947436481200212)) (node (lf 16308953267) (lf 843877) (lf 3457325) (lf 828747553654112278))) (node (node (node (lf 1207006484530044938) (lf 1130512371275055172) (lf 1207006484530044938) (lf 1207006484530044938)) (lf 532541) (lf 139104127590605) (lf 116560312827956)) (node (node (lf 156136825651220) (lf 8707601870102859120652) (lf 156136825651220) (lf 156136825651220)) (lf 114912724033677) (lf 112434528969722038816768052) (lf 9150666019036560490540)) (node (node (lf 97318390243469) (lf 9076870070726705397868) (lf 97318390243469) (lf 97318390243469)) (lf 136903762043093) (lf 1121530463204868280) (lf 972862741059141644)) (node (lf 134702322458773) (lf 7852564549) (lf 3293511) (lf 936838892849070116))) (node (node (node (lf 95668115988618) (lf 1130533262130511942) (lf 95668115988618) (lf 95668115988618)) (lf 516143) (lf 131957436268774) (lf 136352327729216)) (node (node (lf 98967590576260) (lf 7969669061156398088212) (lf 98967590576260) (lf 98967590576260)) (lf 1513271053890756684) (lf 9298262528114529304756) (lf 112163071557696)) (node (lf 97318524477583) (lf 1827027) (lf 1024097) (lf 882790748645785614)) (node (lf 101717107859607) (lf 7986798663) (lf 3408225) (lf 972868789379727398)))) (node (node (node (node (lf 1138823) (lf 972874286937866288) (lf 1138823) (lf 1138823)) (lf 991289) (lf 136355080093924) (lf 3309943)) (node (node (lf 1237015) (lf 1130538760896692312) (lf 1237015) (lf 1237015)) (lf 178127595274309) (lf 132507192074449) (lf 136353804124246)) (node (node (lf 860199) (lf 8560036937906308562980) (lf 860199) (lf 860199)) (lf 134704738771141) (lf 66528440393833) (lf 138552827412566)) (node (lf 132504104607919) (lf 14832804045) (lf 3391773) (lf 1130517865612050452))) (node (node (node (lf 13356032135) (lf 1130517868027969592) (lf 13356032135) (lf 13356032135)) (lf 1564851) (lf 110016824881924623630630956) (lf 131952938975276)) (node (node (lf 5972877333) (lf 1130538762775740532) (lf 5972877333) (lf 5972877333)) (lf 128656552321162) (lf 16443662547) (lf 98967589650476)) (node (node (lf 1053937981860438154) (lf 7969786164642314584102) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 8191327264458147414166) (lf 136905775554745) (lf 698136016963354636)) (node (lf 93089501971846011145191444) (lf 1925349) (lf 3359031) (lf 1130522263792844822))) (node (node (node (lf 112159649513604) (lf 1130531062973005892) (lf 112159649513604) (lf 112159649513604)) (lf 1024061) (lf 9298240007368016167084) (lf 138550545711156)) (node (node (lf 157234323775502) (lf 7231916387398939181068) (lf 157234323775502) (lf 157234323775502)) (lf 8707854109071898132620) (lf 136905641320629) (lf 116559910174766)) (node (lf 8707709976289488486564) (lf 1117015867454570708) (lf 2072701) (lf 1062934733606715404)) (node (lf 9002857884217955877012) (lf 15638241445) (lf 3244369) (lf 1062939682415673380))) (node (node (node (lf 12013707411) (lf 1130522267685158992) (lf 12013707411) (lf 12013707411)) (lf 12953575583) (lf 131957436235950) (lf 1753174)) (node (node (lf 1368103) (lf 6494001592850987663380) (lf 1368103) (lf 1368103)) (lf 131956429430988) (lf 7986667575) (lf 138551351017536)) (node (lf 96218744414351) (lf 1728715) (lf 991297) (lf 1044920335231418382)) (node (lf 7010591510958326464662) (lf 15638257863) (lf 3195235) (lf 1062940781927301158)))) (node (node (node (node (lf 10000375941) (lf 1062946279485440048) (lf 10000375941) (lf 10000375941)) (lf 136902151184565) (lf 16040960235) (lf 3416479)) (node (node (lf 5838921751) (lf 1130534363923857512) (lf 5838921751) (lf 5838921751)) (lf 1026937276964839556) (lf 132507057856689) (lf 136355548954736)) (node (node (lf 860197) (lf 7674674287159932289060) (lf 860197) (lf 860197)) (lf 8117540287063797563540) (lf 8121147449) (lf 136355548954736)) (node (lf 131953275027628) (lf 15101321375) (lf 3359007) (lf 1062934734143586324))) (node (node (node (lf 9597722763) (lf 1130531062167699512) (lf 9597722763) (lf 9597722763)) (lf 1466539) (lf 139104127639757) (lf 112161863598126)) (node (node (lf 729109) (lf 6789068428839538032652) (lf 729109) (lf 729109)) (lf 42336231399437) (lf 16309182643) (lf 7527136367765052981292)) (node (node (lf 59926403915789) (lf 7969822198936891752496) (lf 59926403915789) (lf 59926403915789)) (lf 9076798001593970114710) (lf 136905641238745) (lf 1130494775330652172)) (node (lf 101716973740197) (lf 1990891) (lf 3547567) (lf 1071941933532561430))) (node (node (node (lf 112161729912964) (lf 1130534361507938372) (lf 112161729912964) (lf 112161729912964)) (lf 12685058221) (lf 9298240007367613317292) (lf 116560447045686)) (node (node (lf 1573022) (lf 9002803818478277361676) (lf 1573022) (lf 1573022)) (lf 7449747471) (lf 139104933028021) (lf 7822284277342989189172)) (node (lf 61026184060967) (lf 761931) (lf 1139548161054703804) (lf 1130537656284774412)) (node (lf 65424633159703) (lf 16443547845) (lf 3359063) (lf 1130500274633703462))) (node (node (node (lf 3556941843) (lf 1130533262801600592) (lf 3556941843) (lf 3556941843)) (lf 1581121) (lf 7584211053) (lf 2064508)) (node (node (lf 127005338427527) (lf 7674674278363839266836) (lf 127005338427527) (lf 127005338427527)) (lf 16309199059) (lf 136905775440087) (lf 7896161332227578953792)) (node (lf 8781505959783715651750) (lf 1663131) (lf 8389599329) (lf 1130534357884059662)) (node (lf 9076653869361651826838) (lf 16040911015) (lf 3228009) (lf 1098969578946330662)))) (node (node (node (node (lf 13221666949) (lf 1130537658700693552) (lf 13221666949) (lf 13221666949)) (lf 136352328261812) (lf 1941613) (lf 117658348077086)) (node (node (lf 118208171532423) (lf 1130534364192292972) (lf 118208171532423) (lf 118208171532423)) (lf 15436792007) (lf 1085498367919587504) (lf 100066161770526)) (node (node (lf 860217) (lf 7969930278730879074340) (lf 860217) (lf 860217)) (lf 65426915254343) (lf 8121131097) (lf 9298113888429124780108)) (node (lf 12282405043) (lf 1585320401323098192) (lf 3490079) (lf 738675561106538518))) (node (node (node (lf 13624500363) (lf 1130534360702631992) (lf 13624500363) (lf 13624500363)) (lf 2056363) (lf 132507057823917) (lf 138550143057966)) (node (node (lf 1302683) (lf 6493992581253686394892) (lf 1302683) (lf 1302683)) (lf 59928551661581) (lf 68727329169461) (lf 131952938975276)) (node (node (lf 97318390292621) (lf 9076861042636729712710) (lf 97318390292621) (lf 97318390292621)) (lf 6510288981) (lf 1121531563521933528) (lf 1130504670935449612)) (node (lf 103916265447573) (lf 7852597349) (lf 3260741) (lf 792723704772952100))) (node (node (node (lf 96217938911367) (lf 1130517868967493702) (lf 96217938911367) (lf 96217938911367)) (lf 532543) (lf 7584210991) (lf 1572928)) (node (node (lf 1835200) (lf 7674584203072756809742) (lf 1835200) (lf 1835200)) (lf 1712209) (lf 139104664330421) (lf 131953475846196)) (node (lf 91277957943850287122169870) (lf 1810643) (lf 974959) (lf 1130494775464869902)) (node (lf 135802102669491) (lf 7449944167) (lf 3440987) (lf 1130511269750145062))) (node (node (node (lf 5704687637) (lf 1130538760359821392) (lf 5704687637) (lf 5704687637)) (lf 12953575601) (lf 62129722695761) (lf 136353133035596)) (node (node (lf 126456052375686) (lf 6789149499130388987926) (lf 126456052375686) (lf 126456052375686)) (lf 16309182611) (lf 135805189939383) (lf 116561923440716)) (node (lf 3288719405) (lf 794717) (lf 3187075) (lf 1130494775867523092)) (node (lf 466999) (lf 9076870068535266164902) (lf 3260781) (lf 828759098861748272))))) (node (node (node (node (node (lf 1106053) (lf 1130512369932877872) (lf 1106053) (lf 1106053)) (lf 8120639541) (lf 1117024664621465828) (lf 3309941)) (node (node (lf 954862087049461892) (lf 1071975468972752984) (lf 954862087049461892) (lf 954862087049461892)) (lf 1459221260487196741) (lf 132507192107241) (lf 138552693194836)) (node (node (lf 7046832167) (lf 6789149506826970382372) (lf 7046832167) (lf 7046832167)) (lf 64327135043605) (lf 1112522164304265398) (lf 136353669906516)) (node (lf 7583834161) (lf 15101305045) (lf 3244301) (lf 891797948303196180))) (node (node (node (lf 13355835527) (lf 891813891691561016) (lf 13355835527) (lf 13355835527)) (lf 1548459) (lf 68727060930605) (lf 1409068)) (node (node (lf 963870385950048390) (lf 1130537662861443182) (lf 963870385950048390) (lf 963870385950048390)) (lf 630859) (lf 7986913395) (lf 138549069316126)) (node (node (lf 11745452171) (lf 9076734923155465437220) (lf 11745452171) (lf 11745452171)) (lf 119311441649815) (lf 8120901689) (lf 9150666041026793046100)) (node (lf 16308920467) (lf 942181) (lf 3359023) (lf 1130511268676403222))) (node (node (node (lf 112711552835723) (lf 1130517868833275972) (lf 112711552835723) (lf 112711552835723)) (lf 4094074925) (lf 139104127590573) (lf 117659824472116)) (node (node (lf 156136825651212) (lf 6494001588452941152268) (lf 156136825651212) (lf 156136825651212)) (lf 130305886822541) (lf 112434676557187076642734132) (lf 7822230230848925761582)) (node (lf 130304007577765) (lf 136904298930391) (lf 2072827) (lf 1130522263121756172)) (node (lf 9002857885867424759972) (lf 15906709733) (lf 3457357) (lf 1130517866685792292))) (node (node (node (lf 95668115988614) (lf 1130534361642156102) (lf 95668115988614) (lf 95668115988614)) (lf 516127) (lf 1080995317913796782) (lf 138551351017536)) (node (node (lf 125356406571173) (lf 6789140490831622602772) (lf 125356406571173) (lf 125356406571173)) (lf 132506252353741) (lf 2023543) (lf 116561118134336)) (node (lf 131403519221927) (lf 1827019) (lf 1024065) (lf 1130511268139532302)) (node (lf 135802102669479) (lf 6912794663) (lf 3490145) (lf 1130522264866586662)))) (node (node (node (node (lf 1204359) (lf 1130522265537675312) (lf 1204359) (lf 1204359)) (lf 106115288719541) (lf 136355549880550) (lf 3449251)) (node (node (lf 5838659603) (lf 1062977065811017832) (lf 5838659603) (lf 5838659603)) (lf 125358554316997) (lf 132507192074417) (lf 138552827412566)) (node (node (lf 401445) (lf 7674638258362913259556) (lf 401445) (lf 401445)) (lf 119311307415701) (lf 66528440393817) (lf 131956428636256)) (node (lf 132504104607917) (lf 16980353237) (lf 3440925) (lf 1130522263658627092))) (node (node (node (lf 891803995751956615) (lf 972878684984377400) (lf 891803995751956615) (lf 891803995751956615)) (lf 1564843) (lf 110016382146554406048989228) (lf 136350985551916)) (node (node (lf 466967) (lf 5534689831825006821388) (lf 466967) (lf 466967)) (lf 1679437) (lf 16443662515) (lf 7527082324569524437036)) (node (node (lf 1417261) (lf 8560081975002093977638) (lf 1417261) (lf 1417261)) (lf 9076798002144061571222) (lf 136905775456473) (lf 1130481581190922252)) (node (lf 93091568025198314593337364) (lf 1990885) (lf 3424567) (lf 1044920335768289302))) (node (node (node (lf 918828891447050372) (lf 1062957274601717828) (lf 918828891447050372) (lf 918828891447050372)) (lf 12953559221) (lf 8855504637150434525356) (lf 105565330604086)) (node (node (lf 10671546511) (lf 7305703363693911605260) (lf 10671546511) (lf 10671546511)) (lf 8707854107422429315212) (lf 139104664576181) (lf 7527091336166825705524)) (node (lf 8707709976289488486540) (lf 136354006221012) (lf 8389566573) (lf 1130533258238197772)) (node (lf 9002857885867424645268) (lf 16443613413) (lf 3391829) (lf 1071946881670430756))) (node (node (node (lf 7748434236364146507923) (lf 1044949473161969744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819292335) (lf 131407344877742) (lf 1835104)) (node (node (lf 3691372583) (lf 8560036929110215540756) (lf 3691372583) (lf 3691372583)) (lf 1728595) (lf 113038991888536552793096246) (lf 7822338327135587500096)) (node (lf 131403384971431) (lf 2056403) (lf 925793) (lf 1130531059349127182)) (node (lf 9076653869361651925158) (lf 15638257831) (lf 3309923) (lf 1130533259983028262)))) (node (node (node (node (lf 11074117765) (lf 1130533260654116912) (lf 11074117765) (lf 11074117765)) (lf 105565532897460) (lf 15906726091) (lf 3359103)) (node (node (lf 100615985488019) (lf 1130537662458789992) (lf 100615985488019) (lf 100615985488019)) (lf 1630279) (lf 132507057660081) (lf 138554572243056)) (node (node (lf 466993) (lf 8560118002699601379364) (lf 466993) (lf 466993)) (lf 9003002018649834406036) (lf 66528440295513) (lf 138554572243056)) (node (lf 131954281685166) (lf 14967038111) (lf 3408159) (lf 1071941933398343700))) (node (node (node (lf 11476770955) (lf 1062950677531951160) (lf 11476770955) (lf 11476770955)) (lf 1466523) (lf 139104127639725) (lf 117659421818926)) (node (node (lf 5973155861) (lf 7969660049559096819724) (lf 5973155861) (lf 5973155861)) (lf 59928820162629) (lf 9224480056519836713138) (lf 112161729380396)) (node (node (lf 90673421238059478307651620) (lf 8560118009296671146032) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1777753) (lf 136905641238713) (lf 792718755963994124)) (node (lf 101716973740181) (lf 133056612319460) (lf 3178821) (lf 1130534358420930582))) (node (node (node (lf 1171471) (lf 1130537660042870852) (lf 1171471) (lf 1171471)) (lf 16980091061) (lf 1957999) (lf 117659958689846)) (node (node (lf 1835166) (lf 8560117989505461846028) (lf 1835166) (lf 1835166)) (lf 7449665551) (lf 136905641205973) (lf 112162266251316)) (node (lf 61026049777679) (lf 680011) (lf 1139548161054572732) (lf 698139315632504846)) (node (lf 93694038668630720082395158) (lf 16443547813) (lf 3424599) (lf 828753601303609382))) (node (node (node (lf 434197) (lf 1071971070926241872) (lf 434197) (lf 434197)) (lf 11806208975238779568176) (lf 62129856946257) (lf 116561923440716)) (node (node (lf 100067236438150) (lf 9076770943156391444500) (lf 100067236438150) (lf 100067236438150)) (lf 14295916691) (lf 136905775440055) (lf 9150539929242110165056)) (node (lf 8781505959783715651726) (lf 9224371956932425629850) (lf 8389533793) (lf 1130537656418992142)) (node (lf 9076653868811560468630) (lf 16577781959) (lf 3309929) (lf 1130537658029604902)))) (node (node (node (node (lf 13221798021) (lf 1107982275759226928) (lf 13221798021) (lf 13221798021)) (lf 516147) (lf 62129722712141) (lf 136350046027806)) (node (node (lf 118209782210711) (lf 1130537662727225452) (lf 118209782210711) (lf 118209782210711)) (lf 14362927238) (lf 8892402629997261095088) (lf 105563719991326)) (node (node (lf 3154485291) (lf 8560226089090658467876) (lf 3154485291) (lf 3154485291)) (lf 48934106488855) (lf 66528306077785) (lf 9150666036628746534988)) (node (lf 12148170899) (lf 15101321425) (lf 3162407) (lf 747682760361295894))) (node (node (node (lf 1155085) (lf 1130537659237564472) (lf 1155085) (lf 1155085)) (lf 2056347) (lf 139104396091597) (lf 105565196386356)) (node (node (lf 1269907) (lf 6789140486433576091660) (lf 1269907) (lf 1269907)) (lf 100344237589254090412032012) (lf 112434676557187077582389332) (lf 7822338316140471222316)) (node (node (lf 130304007577771) (lf 9076861048134287851600) (lf 130304007577771) (lf 130304007577771)) (lf 8120901717) (lf 1121531563521933496) (lf 891797947766325260)) (node (lf 101716973625493) (lf 7047258181) (lf 3293509) (lf 828752501791981604))) (node (node (node (lf 783713206178758790) (lf 1044943975603830854) (lf 783713206178758790) (lf 783713206178758790)) (lf 4228309023) (lf 909359) (lf 112163071557696)) (node (node (lf 3557138469) (lf 9076861011850404134926) (lf 3557138469) (lf 3557138469)) (lf 6510223437) (lf 9298276040563618513108) (lf 7822338320538517733428)) (node (lf 97318524510375) (lf 1810635) (lf 210014640652350) (lf 792718756098211854)) (node (lf 105015777091751) (lf 7986815079) (lf 3539291) (lf 891803996086911014))) (node (node (node (lf 117110136283283) (lf 1044953871208480856) (lf 117110136283283) (lf 117110136283283)) (lf 106115557171377) (lf 62129722695729) (lf 138552156323916)) (node (node (lf 1035927981531652230) (lf 7674674279463350894614) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1744981) (lf 1117028513516142806) (lf 123158993305676)) (node (lf 35737416622125) (lf 8389369941) (lf 3318163) (lf 792718756500865044)) (node (lf 8120639543) (lf 1908841) (lf 3285391) (lf 1130504673351368752))))) (node (node (node (node (node (lf 1138821) (lf 936845489918836784) (lf 1138821) (lf 1138821)) (lf 8120639541) (lf 1117024664621465828) (lf 3162487)) (node (node (lf 954862087049461892) (lf 1130534362850115672) (lf 954862087049461892) (lf 954862087049461892)) (lf 178126521466949) (lf 132507192107217) (lf 123159664394326)) (node (node (lf 466983) (lf 7674593222366639472676) (lf 466983) (lf 466983)) (lf 102762089264516544363790356) (lf 2039929) (lf 138552693194836)) (node (lf 106114751783085) (lf 15101305037) (lf 3424537) (lf 1130512368053829652))) (node (node (node (lf 11208417415) (lf 1130512370469748792) (lf 11208417415) (lf 11208417415)) (lf 1548443) (lf 62129722466349) (lf 112161729380396)) (node (node (lf 963870386419851398) (lf 1108016360619688046) (lf 963870386419851398) (lf 963870386419851398)) (lf 15772262603) (lf 7852679251) (lf 7527055302971760164908)) (node (node (lf 15772016811) (lf 9076861023945032040484) (lf 15772016811) (lf 15772016811)) (lf 135804250415255) (lf 136905775554793) (lf 9150666042126304673878)) (node (lf 1089971177462849682) (lf 1594336947366314084) (lf 3506479) (lf 891797948437413910))) (node (node (node (lf 112711552835717) (lf 1130522266879852612) (lf 112711552835717) (lf 112711552835717)) (lf 499765) (lf 139104127393965) (lf 131953475846196)) (node (node (lf 1302559) (lf 8560036924712169029644) (lf 1302559) (lf 1302559)) (lf 8707854109071898132676) (lf 139104933028083) (lf 7822239238048180518958)) (node (lf 130303739076749) (lf 136904298930389) (lf 2056435) (lf 1044920335097200652)) (node (lf 9002857885867424759956) (lf 16443580645) (lf 3359055) (lf 972867689868099620))) (node (node (node (lf 783713206178758790) (lf 1130537660177088582) (lf 783713206178758790) (lf 783713206178758790)) (lf 12953575607) (lf 1080995317913796782) (lf 1671244)) (node (node (lf 125355869642884) (lf 7674584206371291693076) (lf 125355869642884) (lf 125355869642884)) (lf 15034097868) (lf 8121147479) (lf 117660629778496)) (node (lf 131404458762415) (lf 2056415) (lf 991345) (lf 936833944174329870)) (node (lf 135802102669463) (lf 16040927463) (lf 3514795) (lf 1044926383417786406)))) (node (node (node (node (lf 1204363) (lf 1044931880975925296) (lf 1204363) (lf 1204363)) (lf 136901614297269) (lf 136355549880548) (lf 3187075)) (node (node (lf 3691241495) (lf 1130533264412213352) (lf 3691241495) (lf 3691241495)) (lf 125358017388676) (lf 132507191877809) (lf 131956428636256)) (node (node (lf 7046832165) (lf 7969786163542802956324) (lf 7046832165) (lf 7046832165)) (lf 134704738771093) (lf 8121147497) (lf 136354475212896)) (node (lf 105564995961004) (lf 16980353229) (lf 3473693) (lf 1044920335634071572))) (node (node (node (lf 1138699) (lf 1130522266074546232) (lf 1138699) (lf 1138699)) (lf 1564827) (lf 139104396091627) (lf 138550008840236)) (node (node (lf 729111) (lf 6051198665889813790732) (lf 729111) (lf 729111)) (lf 44535388921925) (lf 16577880275) (lf 9150395803058917769260)) (node (node (lf 26941055082509) (lf 8560118003799113007142) (lf 26941055082509) (lf 26941055082509)) (lf 9076770979996205891734) (lf 136905775456441) (lf 738675560435449868)) (node (lf 93091568025196665124454420) (lf 1925351) (lf 3375425) (lf 1130531059885998102))) (node (node (node (lf 112161729912970) (lf 1130533261996294212) (lf 112161729912970) (lf 112161729912970)) (lf 12953559213) (lf 9298240007368015970476) (lf 1490998)) (node (node (lf 8191210140077751713934) (lf 7969786150348663422988) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 7449747527) (lf 139104933028069) (lf 7822239241346715402292)) (node (lf 8707709974640019669132) (lf 136354476007638) (lf 139104664527037) (lf 1071941932861472780)) (node (lf 1499191) (lf 15906676933) (lf 3424597) (lf 1107975678689460260))) (node (node (node (lf 1220629) (lf 1130531063778312272) (lf 1220629) (lf 1220629)) (lf 12819292319) (lf 1974385) (lf 1966192)) (node (node (lf 1324114369164197927) (lf 6789194534027151147028) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 5839167571) (lf 136905775538391) (lf 9150503900445091135552)) (node (lf 131403384938639) (lf 1728667) (lf 925761) (lf 1062934733740933134)) (node (lf 9076653869361651925142) (lf 16577847527) (lf 3178857) (lf 1071947981182058534)))) (node (node (node (node (lf 13221601413) (lf 1071953478740197424) (lf 13221601413) (lf 13221601413)) (lf 136351858475188) (lf 16040943787) (lf 3383707)) (node (node (lf 118208171532435) (lf 1130538761970434152) (lf 118208171532435) (lf 118208171532435)) (lf 179227241136199) (lf 132506789224625) (lf 138555109113976)) (node (node (lf 7046897713) (lf 7674728330355460833316) (lf 7046897713) (lf 7046897713)) (lf 9003002017000365523092) (lf 66528440295481) (lf 138555109113976)) (node (lf 1466419) (lf 1843297) (lf 3440927) (lf 1130534358286712852))) (node (node (node (lf 11476787339) (lf 1130533261190987832) (lf 11476787339) (lf 11476787339)) (lf 2056371) (lf 130307900154029) (lf 131953073193006)) (node (node (lf 729145) (lf 8559955859918876213260) (lf 729145) (lf 729145)) (lf 44535388872717) (lf 2007157) (lf 116559775957036)) (node (node (lf 90673421238059478307651596) (lf 9076861030542101807152) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 5973401685) (lf 136905641107641) (lf 1130500272888872972)) (node (lf 134702591025331) (lf 1876069) (lf 3195205) (lf 1130538756467507222))) (node (node (node (lf 3154370575) (lf 1130538759554515012) (lf 3154370575) (lf 3154370575)) (lf 16980091053) (lf 925807) (lf 131953610063926)) (node (node (lf 15033958558) (lf 8707908114877520871436) (lf 15033958558) (lf 15033958558)) (lf 1504262754050588742) (lf 136905641205941) (lf 116560312827956)) (node (lf 91276186993368266130636814) (lf 190221686292554) (lf 1139548160517701820) (lf 738675560569667598)) (node (lf 93696104730989123407855638) (lf 15369543845) (lf 3359067) (lf 1130504672680280102))) (node (node (node (lf 696341) (lf 1130534362313244752) (lf 696341) (lf 696341)) (lf 106115691389105) (lf 7584211049) (lf 117661435084876)) (node (node (lf 126456052433063) (lf 9076861015148939018260) (lf 126456052433063) (lf 126456052433063)) (lf 16309215443) (lf 136905775308983) (lf 8855401031261475225664)) (node (lf 8781505959233624260750) (lf 6510321749) (lf 8121098337) (lf 738675560972320788)) (node (lf 1515577) (lf 16577781927) (lf 3195245) (lf 1107976778201088038)))) (node (node (node (node (lf 882795696851353733) (lf 1130538758212337712) (lf 882795696851353733) (lf 882795696851353733)) (lf 417835) (lf 68726792478797) (lf 138549069316126)) (node (node (lf 819742003734659206) (lf 1108015261108060268) (lf 819742003734659206) (lf 819742003734659206)) (lf 15436669062) (lf 1085498367919390896) (lf 116558836432926)) (node (node (lf 11745468587) (lf 8707800041680603316260) (lf 11745468587) (lf 11745468587)) (lf 65426780905495) (lf 66528306077753) (lf 9298239989218691383372)) (node (lf 16308936883) (lf 15101272273) (lf 3211559) (lf 792718756635082774))) (node (node (node (lf 3020005387) (lf 1130538758749208632) (lf 3020005387) (lf 3020005387)) (lf 9224227824150015983770) (lf 139104396091565) (lf 1474612)) (node (node (lf 1269899) (lf 7674584201973245181964) (lf 1269899) (lf 1269899)) (lf 100344827939109294114947084) (lf 112434676557187077582389300) (lf 7896125292435443646508)) (node (node (lf 130303739125925) (lf 9076861052532334362712) (lf 130303739125925) (lf 130303739125925)) (lf 8120967257) (lf 1121531563521802424) (lf 1130512367516958732)) (node (lf 134702591025317) (lf 7852630117) (lf 3162439) (lf 891802896575283236))) (node (node (node (lf 86871016292486) (lf 1130531063107223622) (lf 86871016292486) (lf 86871016292486)) (lf 516151) (lf 132507192090799) (lf 117660629778496)) (node (node (lf 99517413499013) (lf 6789077440436839301140) (lf 99517413499013) (lf 99517413499013)) (lf 7583965261) (lf 9298276040563618513076) (lf 7527136373262611120182)) (node (lf 131403519221931) (lf 2056413) (lf 1024121) (lf 1130500273023090702)) (node (lf 105015777091735) (lf 7047274567) (lf 3318163) (lf 1130512369261789222))) (node (node (node (lf 98966046916740) (lf 1130531064315183192) (lf 98966046916740) (lf 98966046916740)) (lf 12953526449) (lf 62129722499121) (lf 117661971955796)) (node (node (lf 319525) (lf 7969822184643240591382) (lf 319525) (lf 319525)) (lf 64327403610181) (lf 1117028513516142774) (lf 131955086458956)) (node (lf 4362477615) (lf 761941) (lf 3449251) (lf 1130500273425743892)) (node (lf 4362543157) (lf 13282196226605860044900) (lf 3482023) (lf 882802294390292528))))) (node (node (node (node (node (lf 1204357) (lf 1130517867491098672) (lf 1204357) (lf 1204357)) (lf 532537) (lf 131957033582820) (lf 3252619)) (node (node (lf 116560313360516) (lf 1130537661385048152) (lf 116560313360516) (lf 116560313360516)) (lf 178127595208773) (lf 132507192107185) (lf 131955757547606)) (node (node (lf 7046897703) (lf 7969741127546529169444) (lf 7046897703) (lf 7046897703)) (lf 102762974726248130400632852) (lf 8121147509) (lf 123159664394326)) (node (lf 132503030849709) (lf 16980386013) (lf 3375389) (lf 936833944576983060))) (node (node (node (lf 13355901063) (lf 936849887965347896) (lf 13355901063) (lf 13355901063)) (lf 2056381) (lf 110016824881924623630630988) (lf 117659287601196)) (node (node (lf 188437) (lf 1130538762373087342) (lf 188437) (lf 188437)) (lf 15772246155) (lf 16577896691) (lf 7822203208151649861676)) (node (node (lf 15771984011) (lf 6789194543922755797030) (lf 15771984011) (lf 15771984011)) (lf 9076798002144061571270) (lf 136905775554777) (lf 9298276037806919712880)) (node (lf 1482805) (lf 1892581) (lf 3424565) (lf 936833944711200790))) (node (node (node (lf 94567463469188) (lf 1044942876092203076) (lf 94567463469188) (lf 94567463469188)) (lf 499757) (lf 9298240007368016167116) (lf 136351522422836)) (node (node (lf 157234323775510) (lf 6789194529629104635916) (lf 157234323775510) (lf 157234323775510)) (lf 8117504253868195217548) (lf 136905641320661) (lf 105564793733166)) (node (lf 6936768500368374268044) (lf 123159866687700) (lf 2056427) (lf 1130531059214909452)) (node (lf 9002839869819446395028) (lf 15638241477) (lf 3457359) (lf 1044925283906158628))) (node (node (node (lf 10134659219) (lf 1130538759688732742) (lf 10134659219) (lf 10134659219)) (lf 12953575599) (lf 131957436268718) (lf 1736788)) (node (node (lf 125356406513796) (lf 8707601874500905631764) (lf 125356406513796) (lf 125356406513796)) (lf 16107839692) (lf 7986896983) (lf 131954281152576)) (node (lf 131403519221903) (lf 1826971) (lf 991329) (lf 1130517865209397262)) (node (lf 135801968320663) (lf 16577798375) (lf 3162467) (lf 1130531060959739942)))) (node (node (node (node (lf 80273610948740) (lf 1130531061630828592) (lf 80273610948740) (lf 80273610948740)) (lf 136902151184567) (lf 7449976939) (lf 3219847)) (node (node (lf 5838725143) (lf 1071984265065775208) (lf 5838725143) (lf 5838725143)) (lf 125358554259588) (lf 132507057856721) (lf 136354475212896)) (node (node (lf 466981) (lf 8560081973902582349860) (lf 466981) (lf 466981)) (lf 9003002018649834406084) (lf 8121147481) (lf 138553498501216)) (node (lf 1080969475564880044) (lf 15101321431) (lf 3522845) (lf 1130531059751780372))) (node (node (node (lf 1006739467) (lf 1044936279022436408) (lf 1006739467) (lf 1006739467)) (lf 2056383) (lf 132507057873069) (lf 105564793733166)) (node (node (lf 466965) (lf 6493920523659648335884) (lf 466965) (lf 466965)) (lf 44535388921869) (lf 16577880243) (lf 105564659515436)) (node (node (lf 59926672416781) (lf 9076861025044543668262) (lf 59926672416781) (lf 59926672416781)) (lf 9076798002144061472918) (lf 136905775325369) (lf 747682759690207244)) (node (lf 93091568025198314593222676) (lf 1990887) (lf 3408193) (lf 1062934734277804054))) (node (node (node (lf 918828891447050372) (lf 1071964473856475204) (lf 918828891447050372) (lf 918828891447050372)) (lf 16980123837) (lf 9298226494919463764140) (lf 112162400469046)) (node (node (lf 15101075615) (lf 8560081960708442816524) (lf 15101075615) (lf 15101075615)) (lf 5436399631) (lf 139104933028053) (lf 105565196386356)) (node (lf 1433647) (lf 136354476007636) (lf 1139548161054703836) (lf 1130534357749841932)) (node (lf 65424767508503) (lf 15906676901) (lf 3539285) (lf 792724804284579878))) (node (node (node (lf 172051) (lf 1062963871671484496) (lf 172051) (lf 172051)) (lf 12819226783) (lf 62129856946281) (lf 2031736)) (node (node (lf 127005875364007) (lf 7969786154746709934100) (lf 127005875364007) (lf 127005875364007)) (lf 14430150867) (lf 136905775538359) (lf 9298077853035035983936)) (node (lf 7010555477762724118670) (lf 2056395) (lf 794689) (lf 1130533258372415502)) (node (lf 9076626847213796245654) (lf 16040911047) (lf 3211625) (lf 1130534359494672422)))) (node (node (node (node (lf 11074183301) (lf 1130534360165761072) (lf 11074183301) (lf 11074183301)) (lf 136352328261814) (lf 9224444023324234301610) (lf 1294366)) (node (node (lf 100615985488007) (lf 1071986464089030764) (lf 100615985488007) (lf 100615985488007)) (lf 127008023044231) (lf 1085498367919587536) (lf 94568603549726)) (node (node (lf 860209) (lf 7674737337554715590692) (lf 860209) (lf 860209)) (lf 1761367) (lf 8121131113) (lf 8855392030659290234956)) (node (lf 3691421747) (lf 6510288977) (lf 3473695) (lf 1130538756333289492))) (node (node (node (lf 13624270987) (lf 1071957876786708536) (lf 13624270987) (lf 13624270987)) (lf 1400987) (lf 139104396091621) (lf 136351119769646)) (node (node (lf 1261056277933637652) (lf 9076464693983683182604) (lf 1261056277933637652) (lf 1261056277933637652)) (lf 59928820162573) (lf 68727597867123) (lf 117659287601196)) (node (node (lf 97318390292645) (lf 9076861034940148318264) (lf 97318390292645) (lf 97318390292645)) (lf 6510288983) (lf 136904835801273) (lf 828747552983023628)) (node (lf 103916265447589) (lf 7315726437) (lf 3227973) (lf 747687708499165220))) (node (node (node (lf 96217938911371) (lf 936857584546742342) (lf 96217938911371) (lf 96217938911371)) (lf 4362592287) (lf 7584210991) (lf 138550679928886)) (node (node (lf 15033958558) (lf 9003056020057410568204) (lf 15033958558) (lf 15033958558)) (lf 1504262754050588686) (lf 136905641074869) (lf 117659824472116)) (node (lf 91277957943850287122169894) (lf 1827037) (lf 9335178535360133824700) (lf 747682759824424974)) (node (lf 101717107957927) (lf 1892455) (lf 3391835) (lf 882796796832153638))) (node (node (node (lf 5704687637) (lf 1130537660848177232) (lf 5704687637) (lf 5704687637)) (lf 12953575609) (lf 7584194665) (lf 131955086458956)) (node (node (lf 126455515504774) (lf 7674584207470803320854) (lf 126455515504774) (lf 126455515504774)) (lf 14430134419) (lf 135805995245751) (lf 9150593972437638709312)) (node (lf 1450033) (lf 6510321741) (lf 3162371) (lf 747682760227078164)) (node (lf 3825655861) (lf 15503777959) (lf 3244397) (lf 1130538757541249062)))) (node (node (node (node (lf 10134610055) (lf 882806692436803640) (lf 10134610055) (lf 10134610055)) (lf 1564861) (lf 68726792478765) (lf 95669054717996)) (node (node (lf 963857191810515078) (lf 1130538762238869612) (lf 963857191810515078) (lf 963857191810515078)) (lf 126458200121478) (lf 1085498367650955440) (lf 117658348077086)) (node (node (lf 11611234443) (lf 8781587017975575740452) (lf 11611234443) (lf 11611234443)) (lf 12618104419557713788950) (lf 8121032793) (lf 8855401042256591503444)) (node (lf 12282388627) (lf 1013431976714764496) (lf 3309863) (lf 1130500273559961622))) (node (node (node (lf 5167751181) (lf 891820488761327684) (lf 5167751181) (lf 5167751181)) (lf 4362575917) (lf 132507057627309) (lf 112162266251316)) (node (node (lf 156136825323532) (lf 8560027917512914272268) (lf 156136825323532) (lf 156136825323532)) (lf 130306155323589) (lf 112434676557187077582258228) (lf 8855355984270085161004)) (node (node (lf 103915728511141) (lf 9076861061328427384936) (lf 103915728511141) (lf 103915728511141)) (lf 123709622509781) (lf 1121531562716496056) (lf 1130517865075179532)) (node (lf 134702591025301) (lf 7315693637) (lf 3211591) (lf 1130512369127571492))) (node (node (node (lf 95667109314694) (lf 1062958374113345606) (lf 95667109314694) (lf 95667109314694)) (lf 4228243487) (lf 132507192058031) (lf 123158187999296)) (node (node (lf 125906229502117) (lf 7674521155976508391444) (lf 125906229502117) (lf 125906229502117)) (lf 62128917192781) (lf 9150688575524852891828) (lf 117659958689846)) (node (lf 105015240155303) (lf 1810587) (lf 1024113) (lf 828747553117241358)) (node (lf 135802505339063) (lf 7449927751) (lf 3375457) (lf 1130517866820010022))) (node (node (node (lf 116558232961156) (lf 1062968269717995608) (lf 116558232961156) (lf 116558232961156)) (lf 869299194305118384) (lf 7584161873) (lf 131955623329876)) (node (node (lf 3825606695) (lf 9076861016248450646038) (lf 3825606695) (lf 3825606695)) (lf 48933972254741) (lf 1117028513516011702) (lf 138552156323916)) (node (lf 4362477613) (lf 761933) (lf 3482023) (lf 828747553519894548)) (node (lf 4362543157) (lf 136905372803303) (lf 3195253) (lf 1130511270421233712))))))
set_option maxRecDepth 524288 in
private def p16568 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1022210c3c7078a108448a416b804a23dc4e0802111b2009447b89a307d6245c29b80a711ca06fc4d6816b124207340f1892307c207c425185bc82d71f0c3e08215042e03d40d981b904ce08f40b589b385a6247a4d7c5bf0c1e16d4186807e935b0c5c18e892303c613fa4d1c911083a00940828904917b0f0c208848308950c3618689bc8e4f152c38a46c189ea07ba302c4f5065916f62e085dd0c12141c27545bb880a0ecc092845d02e50b0e00a82c2861b0c2c18685bd122915ee0dc821883cb0c940f280a08a57103c215450187d225a2232c0cb00b905a60b0816885870b0c14644218606248220ec9af1221021e0088048805b246c01683b5010e10744918421123a1404488852b120a15ec0808465121510862dd8086883b1084043c3b50c0a2414080890b083a0fa40438405122a12441df891c883b1b043028905122e040448581051222107449183b507460e843e1891d077a0efc490891508120ebc3938919136a0c642e085dd0c1222f40e689ac917b246428784ea8e4f0c2426f897f09b6094c2aa46c1876a0f9c2044605876a17a61f584088b7b0f0449045bb877a24842988533136d0c06255823c805b246c1808421124600b42bdc3e500bd00b6016830108422724491452b8a6e26e448c450187860414089890512160fac232c491080d1086295852d136d0c06016830107d62414080890b083b1244205441b8c1e17a41d243018602248c1e184050906017a180c3c307ce1014248890b0226040448889cb1209077e17e832f097607662bd85ba82731834302408787d20f1c204402d92da247448b802d027214140ec8919016a24442968533010e248c490890507c226d418c84a30a9616fc2e0860f0bba17fc30484bb097a13ac17d82fd0602069c0e8891511ca23dc00c850083b314dc4888105022624144d9890a805b245c4e68911005a04e61f2891f07ce022e2ac892280bf156448f402d923a021c4828101121626b448e8087120a0f8c0e6802d124610241d483c7078a245449084a300be16ec2ee85eb0b3e0e94076840f0271017e49189210946073448283e3123a0a1c15c88bd01160e942f4860f0b3a017c0768139923e053c245846481172484491891d0f86103c20d8421083a247c24585070e4e1b0412a855080bf0f8c2ce80ed029e054c46c80338062017a016c1cd07c61f0c3e081e503b2077c47b80a711ca09f410c81b9047a00cc45e8409078e245415c82870b7616cc2ee860d0b3e15dc2de80ed052a053c0458001134600b2019c011006604e4023408787d625ec07c80f711ee078c0ed892303e216fc30785b5010e27060568918810f029c47289bd010e24541e389c0810f1f0c3e0828705560ae445e8011010e01fc2f389cf801a013a4e6c917020a044c482890b07d626ce4d980f69397078c07c49c98ab2247c2418966938f16242c949c5824a08f24d9c9b302c2270e48f82d311b1270600c828e805b00b446c49bf87d625ea4dec2fb06160a2448a49bb8c2217841cc49b987d625ec05688f6936f246405a8910936b0f8418c82949367058c0b449b192b616fa4d7c0ab11ed06fe001800b061a06fc04149ad84fa085a4d5c3b108d50cbe1e082fd05110cb61968361065d2596014896493530bbc19549a784fa03420f8c3e1063a0a520f7c1ef045207c24d2c3c50a6210224d1c02f0001268600380030139072e011829c838f072c11081c692b300a44ac40a586420a62050c0a500160282228c01301c1113622883a9089916862fe85a08a03019c041404b8062012a27fc4ff075e14022bec2670af916ae30585aa933f13f427d81e7065126760f28328933700c40244999817a0122178c2f10965265e2f789958c1e17fa300c03100b900b6016805e8bf717ec300499387e20eca4bcc00b12f1264608e816e8b9b182c2e644ad876615142568372931f0f94202498d8c1a16f24c5c35f06e20b1a4c2c545130926261dd8286930f04ec11e498589520dca15dc4d90aa50146151837705750136026800500a1096e12d808d018d260e12f8055019115f608e818502e50c7e18f857d0b2915561c685549303150c2a98555094e0f2c1d940818102001c04345858c1616124bfc3c7051525f61e4840692f7078407c416987d603da01ac03502d2016a4bcc00d00b925de0d0823c92eb06640f549738196016c006809e8c07006c007457b8af6180a4b8c3d500360a324b7c5dd0b750a6e191829a92db0fa414e496986460a7a0afc0cb12d1056e0af815b047925ae1fb81708b2f099c13f457f8afe165a4b4c05d001a02724b3c41108c125961fb829c92c70fd407c496187ee0a8207dc3f701f5257e2db85838c0e160a2e2c6150b8917de30385f692bb150c2aa495b8c1e16d24acc3f701f1174e2fb86070b6d174630a85d08b8f16242f0457f8afe171a2bec57d0ba5255e126894892ab169c305858a92a716d430785ee92a302e405e805c881b04740b8440387ce100a205c40b074e10324a7c3af076211824a6c3a7075211824a5c1f3046205d24a4c11d0295060e0c1866c928f16bc2c4c6110b112516176831e8bcf06642cdc11d04a208f2234c3810181119e306859a80c7119c1d6846880c3018400480628af315e42f383a48b4718542d1494385de0c4a2d6c5ad0b2318542c845998bca1662309c6150c25) (q (ReplayFast.packedGroup 6 0x20e03e83f1113e22740b180f701ea00240018083091624fc08c8111126e24940ed81d7027e08f409b84150251020e03e816300c601f2033c0670376020a0e0c0170382247a49cc1bd01cd0a3e00d828e80670584019490b873a242a232c01f08c9236e1ce834685830054160459f879215ee0dd80e6854b009c4b641dd815e24da0dfc2a5082d05760cc81ec80fb250403e81bf127e057449a81010226042c4978937124a0b0c00b892111fd05760df893f0006077449780fd020a249449b801711ea057449c857b059a24ea2bdc4950c2209d6058893c84330fa410bc5370811057605380b111fe057449e41dd82d2236c169893907d6227c44e81dd11fe02ac05380ad126e23d449e859f04fa14dc2bd41dd8586057449b80b5127906fe00181090232045c088892f126e24d4492801711ea06fc49c80a711fe0784079816105a6236a0dfc119126e042449781b3014e23fa03ec941113e227403e893f037e249407e810b021e24bc49a893707d605a416188db11fe029c05688f5127a09f429b82190372167c01482d3127106fe44f889d0792039c0728251129623fc0df892f020a040449b8935026e07720dfc025037d07764a588ff113e22740dd81b111ea08f4058827503ba24f429b8216929702ac0538937037623d203ec89f113a042408c8117022224bc49b8935124a252c005802511fe029c47a81bb00f9252e09f859f074e039c07281b1026e056c11e81db01e504fe09f81b701c1251e1fb80f692470e5406c4921814e23d22dac5cd0b69247e1e980e6923b0d5c195491b84a2252248cc3c901c906fe1f583c901f203dc07381bf01c9245e1ea80e6922b0f54072491182820392485c27d01b1175e0b685d6920b099413f48f78a1a0ff2092c125076523964a983fc8bbb0fb42ee48d9877e00bc097804112be0a1a3e1c3e50786120c20247c1856626223dfc39501a51b7e1c3841c8d330edc23c83fc8c2b0bec040407b80f601aa308c5370815183e1e082888c1b183434f808d0dbd1836048808f0d31182e10f81f28c130f9c29684088c0f0d841cf45ff93620a522dec5bd0b6d17f63de87bf06e517ae135894a8bcf00042d942a187de0a822f2c2b51311129e2a084a70a7d178e1e6828c8bbb253c27d45db87ca259a2ecc1630baf0fc407b45d587ea267a2d8c01f12e5057e00f815e8577150c15d405185b601422c7c5b10b1d17262f285e28b8317742e045c38bfa170a2d3c60b0b4d155e30885568aef18542bb45a98c2a16a22dec6070b91160630785808003183400043a58bd60e921aac5db06a916d62ec83548aef17541aa45578bae0d52000c57700010bc62a282f08aab150c2aa429b804e0a6a2a9c02512f5154601389688a9f0fac4be4035804200d2035c0bb00d512ce2a284b2882f151c20b44bd8a86154a210c5430aa110762a1854e819b02e4066430d8a86155a02fc02500bd0b0e01289be82d300840b440fb805203ea160c2c105190a7e23783fc84f70fbc14e41c9879a0b0a0dfc26b0bcd064e0eb823c80bf079c4b1402d805a042448281191222017c0d988f7138200b408c8911083a242c3e087c30212241402f802907ee167c13d81b311ee029c47281b9010208641a0829e80bf00b408489050232244420e890b122e017c48c80ad0841017e01681191222246c472891707ba16f418b82950b8217742f985bf0c1e17fc2da8109120a1074485830d04fa245449181c900be002c00181bf010624840d383b9094612f42af83fc80bf00b408c89110212241420e890b04fa245449181c9122e0f742de8317052a17042ee86090be6064c46c805f02c626ca02fc02d023224440848905083a242c13e8915124603dc1f8805e832705840798193039a11b427583a307f9246e01689170212241408c8911083a242c0538421884223da2dec02d122e042448281191222107448585bd08430784012842101e516f647b89c1005a042448285bd0006002c47b80a711ca245c08c8911083a242c13e8915124626bc0f8491583c614bc10b45f583c6172e1fa80f48b7b23dc48b802d02322444084890502d6248c18e86688b3f03e407b81d702b5167630885ca8a03251c139442182c2058c4e1441d822e00b218dc31b05290726286802c836707844ac418f9376172a0b5c3f513950596014896082bb009c280414f87120c4a052c3c106061302045c0cb013d00b648d802d029e009c47b815d011614dc4e0408b804e23dc014890513820fa4080890b0816122c48f80a501150576013841c829f246c01689a3122e1f0c3e0816b120a0f8c0a785050a6e14b42998919124624844da8319094617042ee860909d607342ac891f0202242c24580b111ca09f410981b30372064c0b2815d0479054e1d68404829f246c01689a302d6241448b859f0202242c00f88d90f861f0413e8219042e06640e681dd029e06e411e82d3123e122c0ae8192829f0f8c472814f01da167430785b505a6247c1f2848b080a0ed41e3891508420a220a7c14f02a6247c1f2848b080a063c1e282510391167e47b80ad1232268c05388e5037e24840b58917120a0f8c080890b04fa085c0e685bd052a16fc2e0860f0bba17d42cf80ed029e06340c9812b08da122c248891f135a24722dec917062e0c742de8922935b103c1de854b085116f61f384fb0756) (ReplayFast.packedGroup 6 0x4ac4d281cb043200041b8835f058e22f403786b38f9620dc44e879280df04ac058806d0dfa01d4039848300de220a10cc0bb017a02e43a28219025a1f1c00780170f1a040408980a70fca268441742198e8a21ac10c837101760d7c05e810b0f8e180c16386b3001e005c06e878d00e61b4a10cc0bb017a0ad44e18846836700644d2896d017a02ec10c800f02161f1c00b878d0f5602f405d800f02161f1c00b878d036602bc41747ab814e1eaa4b3c4c5096503561cf827f01a913661e1823306da10443e183b30a6614b42594219800213641e180190202044c4d987d3113a08643bb80b10fc11ec605387b090b7131425e44d9934a26da0e5c85b134a136400c8967046e08b40e581730202251c3f2485b934a13644b38237045a216c4de89c09393044c41749a193421eaa4e0c9a509b2259c44780bd017227024e1c603056d270616980650ed126de4db801889b300644a8896709b20fac1f481010eaf1fb43ed82d30ead26fe08581130f7525ae112823307d6101425589b101f2134400b820d0389259e00089a5003225ac4b383f1136f04043f2496b80020f944b3c48512cd072e11b822d017a02e4032896b0395269608b801890130fbc2304805859e25443b047fd8176005c03f47338822264a098c225045a02e413f80d08033006440689b10222046408487b90ff21f3c00b877b0172268409846fb823204443fc857b0f710a361e682bf0519006605d80bd0032003a26cc001091e0f1e1e184068153133c25e4019800202a400c4217841e0342054c48f0786101c11b822d07ca0fac1f4881502e220044db82d30eb5006600c87fd01521ccc402898b056a085a0efc3c103bd085e402880906ce0d7c1cf83970df502a600c87fd000202a44028733056a262c33240a98786123c30884070ff20fac08287ce80df0f0c1af836d0df21b4c18a84d9134a0eb4227403d87d6101a00cc0010786006c00c87b90ef6043c07e87f90f9e0b0c1f5879d042e02a44044001936201bc00087fd00361ee401e8111021e03f440687f90f9e0f1c29b85e88263029c3ce403d803200f43bd400180de1ccc40889b1077e0ae44df813100021ee201ec0b11011000600b877b050e16cc01e8000937f0d7c1b88281059601bc3998811044a08dc0a582b90d6523664a8876c8b771a94437406f80de089411b814b0b761fc608b888a8b77042c3e483c906e208dc11681010226038c3f4883307d603dc4df80f90766083420b80830b751cde058887e808300bc02046a581720ec61ce80d280df01bc3528951022e1d141f28745044a08dc0a5822d0202042c089872f0e5a270439b80f701f20f2407183b1041a16ea037c9b100de1fc408b89510ed11fc608b88d9108e006c15bc10b0f8d04be15c828680df042c097400180de0002097c2b7136604bc4d88225046e052c1b880bb06be0db405e8603002e0f241658113138626bc18a81010fae1ddc3f882b906061aea4e1c1010fa50ade08986a507ca04bc4d88225046e052c07b82b7138611742a748d98572236215bc7bb05861e6415b84890c221f1605687c4856f089411b814b06e20d7c164802d056e18924e1c3e5044a08cc00b83c90956264c4df81c5099210224dfc23306da05ac4df49c184660db439687450e6e0f241f5816b076626fe4d784b28d4b08dc11686a5137b25440b949a183c226824ddc0bb017202bc05387bb0f32078404e46a58d4a042c4dc477580321dd24dcc9b3022e03dc1f587c68d4b089411b814b06e202ec1af80bd0c060b2c352884f0e9a0ae409786248d4b0d7c1b880bd0176180c1658225046e052c35281010e5e03dc1f581170e891a9609789b90572116c35249b982021f5c07b83eb022e211a4dbc0bd01720192394c2cf0e5126ce08581010f6d26c605d80bd001d1ca64a8872885770e2c12982ba935f06f407140c3807e030a04cc37911e9025604a8099001d155e1bc8556935b0cb419882ef069d268e21b842d0765267e1d783a709bd26261b4836306550d4e1768335060d06b610e81ac855b0d4c1568304826b05e408d813492fb0e1c4ae497b85ee01aa4b9c24f12b925a601080f28407090c06d8203035d16661e780e483bb0f2c0ee844a82b316640ac4963879e038a2ccc5990b490af615182bc92c3134425e495f887210bc1d9493f84aa24fa4a5c293064d250612a8387097916ae2d58594927f0e1c47f493d87e203d249dc02102e524de07e892a926b163c2e7492f828e0f3c07349258452071216bc2a305ad2486010800e91ff10f44ae429987e60a6247ac0730181227e1f284068c1f170c2c645e387a6038a2ebc2a906e5167e00c85e281c3005c07044ab8792038a147c3e509122534203427b804609ea13ac3030c1d04de1ea82c0810700842eb407d810624bc03e80fd026e005c49241dd8762137a09bc07d010624bc07e81050212249449b859f127d01f647a81dd11ea01f409b893e83af0f5414740d784fa0e7406b413781060424497407d810624bc03e80fd124901f603e83c9026e24d4245898f0a6e09d209bc083020224ba041c1d7127e12ac49b82c311fe24840eb893f095624dc0418935026e227600b859e8957020c0898934882b08f4148c4ab0349075e04181d6810b004404241d7822e24d209fc3d500360a4209bc10b124904a60d283ab01cd))) (q (q (ReplayFast.packedGroup 6 0x16c00c802500c10196032880d02221ee2032c117056d0186015879d101a04443dc83cf00b6006400186fb014e1dea023c0470232045c3fc404793922032015c13100560f0c304402b8056011c02d8019004a009c00f809f00de07943ab81010eb60b4c400402b808e016c00c8237045a02e403283e907d60f94030802a80cb011c02d8019000624641e180e704660db405280bd037a019205ec3c3008e016c00c800301ce08dc116823306da07b405e809f004203d40b9841107661324259409f81aa027c3e740d5820204143fc40bd845a0d9c1e1822506be02e4202848f01a90296023805b0032000c48c83c308120f0c119836d0a62019625983b3085e0f1a02dc0130289011e023805b0f7226fc161879900ca14dc3e240658f8602943e585590f99016e087810b0ff2016c03280a5846e08b42fa893b02d5019602d88150ab2206a02dc3eb09b1011e4d987cf01fa1ee200ac001029a037400a80470a9d0056052806508a603740a1805b0006124411b822d12a20052052c0dd09220f0c1f380bd080a153c292805b002e0b42032c4910bb603741e180650fda076444188a501fa04140a18371106e1acc071884f135e069c450812d0946142c05243718036016a168c2250466153c0e28143095505360a68000851f17ec260414d808e0a3c0a6848a851f019402d8017051e21ec05a882e851f04643bf80b11055054e23a872280cb0dc4112835f04661a9402383b1079e016c0a180170026006c07182c7038a054c147806505a1054e24880710a62054a168c3710d4a0d7c1d8805b0036004c1638003008e1764226858305a2209c08c886a8b0720dc08c888e85a30b443b481190ebd11360a183cf092225ac22643b1808e153c1d880dd09150ec6023854f01ba05320ecc7ed01fa1f2a052c1d901490a3e14783b08a9f153c08781050f6d153e3e980fd0f75122e41781110f75053608c814c876320bc08487d2851f046408287e4829b043c3e34145879e051407240dd89220f0c01e40bd8a5a100a038c4910786112a02dc1430b3100be1e98938800300bc000881100b600943d781170216044c44587c90a9e20ca02dc00109162042000c00110fe011c05a8832808f02e44d3402f808e1d24147888b00b6212c4d889510eda00bc1dd835f06e20b2c11b8225005a053400b80dd0f2218f403c80710bce0a2202dc0bd0176180c3e4828f00b5000600085ba808f0a3c44580bd0b060ec4023814102221f221d8c00110de02e4008879101620ec443f458390220a3c3f84581846e089405e8049009a004c0a4428f800221bc4b6885f12a21db4169828f112d013e24a8610802b05d40c84001809e00043a482d9046e089400a80b90b02269c4194581809e16f200ac14906e20d7c05e804d008e0054162448b82021fa2027c48b0fd200043a482d9009e050408088108917122c01080290b061db22a7c89d014e1e42027c01306e20d7c05e804f122a0b12245c0010e9202f400982d906be0dc405d8603058a2662000c03b09161db42a780010fd1153e074858109161db4082854f106622743c885e5003e029c3d745e5891623622c0c7c90b02016e088888a800302f405c80210002058402d406582c201922c0c48b0eda00ec2c087e902d2008400c458181fa1f22245c03b0916160400c80290b0516f608787c88b03122c2c081630396160e167885e89171fa4082854f020203f441988110f9222741e487910916160616888968917122c4c785370e6d153e3f4810911150e862de828680cb02f405c802100c90a161fe89530bc9086610c865f0ad21a3a10cc56f0ace1982030c17100c1079640a81010fd9072e0148946836706cc3e781170fc906ce0808109101905b629a84bc828f02e4069409f82261f4a037c3e509b10106244889e805b199401f8622803308dc11680bd0172072c0d9804110ae027c439801902e201941698764803300640e589a5043201040858113005a209c44e82c30f0e029c3d34041808206cc0378147056a1ca439d4147900a20fa037c0410032072c15589a5036608640008371046e02ec112836706be0db405e8603028e22f403782cd02161f2a04fc019000226940e581e5043101be08585fc808300640e58001134a06cc10c80410e760404085872f0e5a153c24182cd0e99010600c810b00de00640e589a5036608641b88237017608941b3835f06da02f402081470bfa26cc4df82c302d61e6419887cd063a1af44dd800f0eea262a020c019039626940d9821900820404089816d0fb501060e580bd0176180c0378019134a086404f85bf12b61604020810102260b341d0828505f601d43fe85828743213c1d087608b071acc3bb80830ea5027e0e5806f0032269410c80010226027a1d0c0830fad027e04f83a083cb10441f2848308c1027e44e81010b0602ec05c8777014e02c43cd87e103ca027c3fa831707c20a522c1c2c3059a153c24187b10d650e8608087d3074216dc2c18754874302f405d8603103e02e4143828507420bec14a87fd062e1dfc04f80a70f411d56020875f01060b3441b412d909e1acc41b8275135e2282037c019025a072c4d281b304320404089806f0fb61ef40b6c823058622743d280a70f0501be00c81810226040409680bb017a0b34167806f0c061edc3e589b902da1d52037c019025a) (ReplayFast.packedGroup 6 0x1e861db812e8f3b1f7c3ec80150fd511262a38543028611223cdc0ab0f591e6617d834689131484286883c890b151c2a283d507650a0e1de82fd05660a0a1d0c3bb0772214a170c2b3077e0e84170410b85c60134244848d0216121446781091185121608b82e30912013408581011189042e171804d09121214246846d12ca1e6446a88cf0216044c45f88d30366235c2a586df0ce11e6608881170232231c45c88cb036625c41ee88d1119201941ce88cc8b2f08442cb479383761142374c43f09390046205801107ce101a36cc253070e25820fbc08d04b607dc26c44bf837a12fa367c14102991ae60a083c687c70f8c14a40118d721e4c1e183c90db21e64374808509ba089437d86cf0dc61abc370807901b600fc21288e7002223023ccc56d0d711b662af86b98f260f0c20083c90a5a1ae43cc85630dcd1ae604284dd044a1bec37386d90e021ae437e81fd00f2036c01f88e3002222ea3ccc4010e251e4e29283c30f260dd433847938802157c33646078706181c187468d8ac21a323c8c0bf0b8e0e621bac24f0841063e1ba818f06a51e361c1833f12851e1e12489c7018d1db604589c7013d132621d84dc866b093c22e42f98316132211bc5610669089612a876c8133091404c41a383460be20cdc23700021064112814a8263091c09840fd833603f21c4c30b07111e0e18481c48eff095c04f477b87ee0eca317c05f064d049e09384168ba7174c0db880f0b0704243e842f38c5e160a03dc2f300f51dde2b3866e8c5f044c08b883088d311a43174729879e113a381c37706ea19ca378c339066e1bc20bfc24702fe04c207ec90d01fa24a20cdc10b0202241a03dc19b00f50c7e1e6828a836f06dc18f410f821e1ca408887028e53046408747038212240a087c703021e03f4496470392260414484462f89a6249c08c892a89a704240828932867b0cf419c870282fb05f4269862e8e43188405788ee8def0cdc19e83390e4105f60be817f0c3d188649880b111d9165619c866689a705e431044c7898e134a26ec38b0ded074e1af8729000106a60cb81a901fa074a0d4c197048a01cc12d85950351074e131808d03a6096a02ec3d309b90016002800300b90eae073800b075606923bac1a504791db622184cd084112be25781a48c23097430847698bc6258c210420380e6080a3b2c24f043b099410e4761832e197a3afc24f01511d6e27684f112bd12b61f984ac8eaf01dc1a94755875e26aa3a9c1f703551d364c284e08e93095442d474384aa08f23a0c3cf088d197e122865f0d4907560fb81d48e7725540454661848a01cc330808a896312c417b81a48e6f10f42618420896706840f542f985f212ca037c25500dd1cbe134821504fd0876107827e81530e2c0544157843a06540ab465f80f2197a396c43b08391bee1c686fa8e5310644b94723849e12f237dc441099a10721f4c3e907651bde267841c8bb709b42ed415783d603a40ab46bd878a1382359c38101151a96122837d00f20302347c01b122d19862c585a70351165e0c485968b2b169c2ca465f92aa06aa269c4d30765130e0a58149097f004c48f43a389860e8c25f41c3838a005c0e145ab84c6031a064c26301911666000823c82b702e413581e102c216640ad41d38b56074a015c173005605c2224c3cf08911846274855a812f151c4e24093812e024c00746098496165a1d8c545076103e60b9816f07e203e22fec25312c117c625b857883930bbc0e4831489b316542c280b6887309b426c43358ac610e2052c3350149097e0e183cf04bd179e1a089428bcb0e4c066438987120b122edc39301360332188c36b06ba0c421a8c37d06a1174e2e98937121d174e08481111201172e2fb85f086a301d406041b18a8609441a8814906be06f4186413d84a206c409e45bd80ea0d4a2ddc267030a09fa2d6c0d304d209fa231c3f108c5166e00480f2899310f424c44698226045c080892c84930924234419d85ea13b4264819c814b0bb4052459986ca033209ec13d0479160e3fd8119101d155604888f88a9f16a42c344398aba1bda119c4390465142e19a894489b313d404d81ec81f7000c07940258b9603ec07980250659135621e80848917138c229855a88bb10ec2aa444d8a8e048411e40df84a2037c26a81c2888b02ec0cd859a880b016420240f7804a03da217c5d3085510262088148880b015c007419d833a12ca12fc1c3038a005c07241599306097c0ac402182e200840b943c780262462010c02101f10ec60ce823c86a309441a843678b5a09ca1a8c149063f06c411e42d1824206fa15bc01312210ab61d9829f01de07aa14fc4ef09e60eca119c251030e037c116c11d0291079622e845f076507661a882ac80c30f64030408b848a23d200fc01f0115030e12380c2810b094c0424033804200ca0d9c3d3135d05ae1e480e6829b006c48a4145849e25f2061c37f018504c61bf8501018504b61bd80750492030206ac38505c60e7a05ec7430e820dca052c31f018d027e04780c6810b1344210403182e205cc018892080df11142aa40118022273c042406587760cbc28d88e480c30edc14f404788222022015c0210c010066009800e802b0afc4b84001800200540158065079e016c00c8003008e039c0dd81b3004a018408b87ab0f19018601581b300ca)) (q (ReplayFast.packedGroup 6 0x440a9883111260704057878e851304143f3415380ce054c1dd857b022a20820a9c067051217bc4ad8153108a20b444383d3050e0b1c08a880a858f0dbc1b2835d06d61124163428987ba019c144882d110e0f4c334850507fa11b423a870b11090a26033815382a60f4c1ee806703e215142a18119107a208429384db05f60a242d9898d063a1f1418b8294863b04243ea4153823220ea033c1f10022122402e8067112622a429780ed88ce1ae2033c48900ba07c400880ed112a21541ee83a10a2e0c741fe85ef12b609d4144879705f6019c0a9431d88ee120403e84491039054e008889507ba1ed40a980a70f2d054e02e83a1002e06ec1e7807d08ee215428b831d07f903b624480110a5e054c1f080ed076a1e3a076c0ed10910f86297846708da01741ee83a102121f641da83e10ef1119e2a283f503c613f20a9c4890a5e00442a283b508ce0f740a984fb09fa0c5c0f181090fb21de42ff827482a70044244852f076a0d741b5805d062a119c1fa83ed09a61f643bc87ef0606145c0a944d38912004429783b50212119e424878f01db09d42d98467131a134c1eb83f507da1f9c44883e3062e03b427f44d38a8a13ec27e831703c60f8c3f343b58a5e00442a28017037603841da83a7079e085427d81e3062e134c424888d0fce0f8c08085bf101e256c0a0828705721d1a269c3dd0a8a13ec18b82950b8217cc1e0810908ee1faa244c1f100220a4c2a2836506d621f4422888907ba134c44384890a2a17743c58017074e13ec4ce84fc8bbb0a4c2a2836b06ca17543f182750b66119c4c683e3062e177427f888501db073422d80ec8a2b12242698887108a21f41dd85050a2a1e2c13a895b0bde0ff423b848111021124405451590fa150c00b83cf110212ee23b854b0e2512262698887108a21f424484bb0f15134e29483f2897706ec0708109022e1f8c40581870be9122623683bb07c309d44ad85ef0783145c1fe431d8bde256c30a828883e31c3c269846d07c200441ae836b03e2017418e88490a2a214c1d083fd094617bc2f68995131a0a5438482fb062a12ec00b83cf0a96213218ec3e100220f041dd831d05f612242f6898d0e9d1226236848907f91d3e1f082950e130c5c46d431d87820044236831d00ba0f841ae836b0e12005c18a86668e130e9c2a986b9077614241fe85ef12b61f0a1e0c01108da0c7402e835d06d6224c1e084a30e1216e42fd874f0cce0c5400b83cf111a141c2a584ba8e9f0bec18180670f1d1c261e0827505121e3c17d8066863b138c14983650a860dac198874f0f5a0c741ce87090e0f1584383474f86ca138c1b5829306620f841dd848907fa17bc4ad839d0f321f0a0f8c4d308da0f84008887d108a0eec3a787a903e217042f988f68e9f2114269801110fa1c3c1dd8109022e1d3c3f1880b050e154c224848d12b60e9c44088850bde1f5c030474f86de0d941ae836b0212045c3f1880b0aa611241d382c791020adc163470f89a61c3c00882f3091a1564448470f89a6004408c855910721234179470b822a041c40584630fc5134e00884d310fa150c286855f0ad60e74387450d8a861c4c2b0839d0e15134e2ac83e10a8e150c28684d310a20eec3a78899079e112422388170556120447282868e9f0eec28683e108ee0ff42f7895b0f42045c143874f102e0aac0a0804c88c7151c0b1846289a7151c4a6846107e2134a2bdc3bb076e1f2a269c0110af60eec1db83a1108a1f64426805d02061124269457b8a1a0f8408487d9022e1f4422482b70fd61cc423b88e50f411226271850700ba122200bc0170af51f5e28285090cd2221a3e9c1191069141e286850711251ae608487f28cd315142a181c10622136a163c2b9017900460088669092a0b1c173466980820f9c3348559103919a61f383eb020215643fb40418792151c2a283b280230f2402085470a8a004440b81010fde0c661f583b285d304043f7401187920104149836506d61254163801105d2229c1ce8327110a0c6433442c7858a0dbc1ae84490d720b2a162c36f06ba0b1c02d82c48f9b0dbc1ae87cd029a0b1c24782ca8f9f089c1ae823506d6135c189853703891f3611c836f044e0d7421f82c9092a052a3d7c4ad12e11e761f483d50bf30c943e487e6895b0dbc1ae83710d9e0b22147c1c10f5d00be2a3836f04760d941ae801b029a0f54347848512e2075c0958325095a069c1f782ab05f61e743ea87f70fde00bc29587f30bf2128c14743218642075c286836506ba151c1b7823b07aa12b444483090a2e22a2190c5050a8a211428a832110a9145628285150a1220841f988528857103c237842a8f97213422487fe87d30f241f447c98202203a3d8c54707de1ec43e3c48d08c11e6e3db822f046a1e0e4b281f28ef71e6c41843258a8e15143bd41e7864a079a185c1d706161e0a0f3c54507ea079c28147c58a8a0fd427d4067802e019a3dbc5450a5e0c821f9c5450a861eda190c3f3064213ea3e1c3bb05111ef6432850910cd04de00d8239044e04da3ddc3b70772226c00a887680bb15142a181bd0a6a01723dcc58f017d1ede0de805c8f63151c11c822f07de09ec0b7846a826f04dc146814a8f5f02c43c7401f92f2007a3d5c5430e2a157c38843e98a8e15141f447a7802605040254449892611223d2c0b50fc5) (ReplayFast.packedGroup 6 0xf64032846f076e00444208803020e044c4ad85ef02120ff43ee850508ce0fcc3de4113825e1cf40a084bf08a221940dd82750f09041e08c882481c30fec17940658022019443080e110ba1124072c117100503862248803079e151c2a2810106321f72032c3e900ca22341e784490bf1035e08087e6819725943d840658096112411382350fa604243f581cb12b2056c0f183f70aa60d941b5816501ae0caa025c965058500a600882c510b20fa4436802910e20f3c0f383250077201c08187de8053012c008885907d221b403288770076210c1dd80cb0fbe256401481cd03c621e425183db01c221d42ec880708f60ff42f6813909d60c5c15040e187b6128c1dd840f00c2106c2f740cb802221641f4810910d90196008885907d221b42a2854307a6070419280cb00bb017403240cb8fbe041c41440678a96150c37f40638a8e150c394404b802221641f4806710d900ee284851d0a3621e441487b710d1004600882c502a6012c031886d0776032c43b81130076038439f801308a2039403381bb0f1209d44ad85ef01fe0f743d3876705a621d44a6846d0781038600882c502a6012c031886d019621dc089803b10e20eec1ee8547025e256c2f7815101c206ec4148107022a14743ef880700c2058c43a4151877604bc4ad85ef12de0ae443b835d0a860dac3c4831506061aec38c841f074a108c25b83fc8227079c07f403b8256054c008804b00c621b41dd8871007621d4207846f02261cfc15c842f025d044e025801100c6044c436403b80960044031886d00761cfc089c14101ff045c403403b80960044031886d0a8e08e4113803b01fe052a065c3bb0a8e0f4c08b880703ce0adc438873f057204bc2db85f7019604ac215887501ff058c08487de819706cc033c1191051018e0258011058a0f2403181e7100e032c0e0878900ce0c44298805d105203fc2f487de81970f242a385450632012c0088877058a0f24031805b10ea079c4038153047208bc1ae836b0fbe05c40a880ff105222743c4831506061b22031c3c90096054c00885470a8a21c4165887507be103c1d983e707d621e43ef80630e7e0f1c0a08101100d018e1df812f0b6626342bc84e707c5012e2a385450196012c1e4828e80b7151c2a18483088d012e0a9804b05660ad4031888d00b61d1a031c0630196054c02582b50a8e1514089805b079e264c14a411380c6054c02582b30511018e0a9804b05660ad400882c503ce1d2c3d382cf0edd012e0658011058a012c17f8113111a018c18e880e80c70a140b380628227012c00882c508fe1bf2041c547047208bc230806307e205ba025c0cb00220b14089804b00b6079c3a382cf0e56020c161c109022e1f4214ac73502061cc2025c1130196004416285470942058c02582cf052a1e9c0848730852b04243ac404b8e8e004c0a0804b050b0b3c3b5411388da032c0a98011058a151c2a182cf022612840b18285111a1dac1df812f02ce16cc4c6846b07da22544da887d052a0174449854b0dfd0a563f3810510610a162a380cb02c6054c14a828482c7058c1f8846a852b042411b411382a611b416780cb00220b140f38113050a203c080876b01061f9a142c3dd07760a12089c011058a079c1e780cb022608dc08487c8846f14143f385170a421fcc1f987d48227151439940cb80220b142a38543059a032c0898899079e113c0f388170a8a045c08088910fde0fac4af411381960b340088153058a0efc15982870b66256c4c685ef052a0b3c3b88237102e044c08088390fde22741618795014e1eca11bc2b308da150c0b482e10fde0e541cb8105110a20e413e8537046e19ea14ac89107ba04640848699052a20e43f7850509ca119c45340cb859a00440a982c505fe2264159831b1122032c40b831d88fa1bf2065c2cf0ee205a43f78105107222743ca80a70f66032c4d3431b82a60b3400882c505fe226415984790df90bfe2a385430e81054e008884302a60b34428415382a62124165c3c90527151c2a2828f87ca0eca0f3c5470a860f3c0a1844e82a7004442182cd059e21443b18083016704243ec40678a8a150c26d85310a6621a4059882880670bb42da83528023019c0088033051e0044019884900ce0ccc1ae854306d60c3c44982fd065e1c142d9898d136a02b444a87ad00be1f9c080880f0892152c446403380ce0ccc149854506ca0dac01985050a36144c0a988a9021217543f9415387a619a2019c3dd00ce00cc08481170fb21ffc163844910a2213403085ed131a26d418d885500be1e8a019c11907ba004403383330a8a150c0a9803307a60704032c1bd06221382019c06706660f741ae836b061e00cc2248543022e206417e80650abe1c12019c06706660dac1ae830f0066079c08b881883cf079c144c117102500ce03383dd0066226c08480650fd60b1c22a88988067019c199836b06ba0c3c01986b903cf150c17e854b0e0900ce03382c703ce228c03085ef12b61e84169875100661dca0f3c3dd08ee01920a9c2f3089204243e987d502a620ec032846d08de118c41c415386660dbc1ae83d303820adc188878105961ce417f82b90df1019e0f3815300ce004408c854305e6112441a854b0ce107c62a188350a2e1c9a0f3c06703e2004443e8831112a1dec0f38288858f1234231415380ce)))) (q (q (q (ReplayFast.packedGroup 6 0x1c342b08714802b004400d8015002f0f5400b835d06d60c4c0eb40158022006c00a803b005e0464017883b0a8207c201dc011002a006c24283d707d20f941f3803b104a20d44168839107a103c4da85bf10760ef4251841a80770fac08287a4805f20c405a887c803700443478227046a0c2c01480110d1e06f400d88770076121401783f510f214241dc84a30a8e15141ea899310ea0f5c0d3847507fa17bc4ca84c105f604fc25680fe803700ec0088485005e0fd42a3854507aa264c34781bd07ae069c00d828d03ae0bec0208899114e228c1db854b022611dc1fe89970745010600889710556006c146803b090a00bc1fa868f037a0f5c0a6812b0ab201f44548477076e10ac28b85cb07f900ee0088485005e0fac014814d00ba04dc436402f80520044242814d005e04dc01d886d07ca14dc4b886e9081500ee0148011029a00bc09b803a805f004434781bd0082013c02e837103ea0ccc0148485050201841fc83210f7604243f587ef08e200ba030c011009e01741b8806100221a3c0de804f00ba019424680630a8612ec3f94063809e042402e404f8022013c3d7405d8052242c4364041802200a4242814d07ce0fb402e86cf06e2018c436888d112225c4238850d05c60102031c01100ba14bc24283ed07ce150c032897102121fbc11b871508ea15742b0871105c61c3202ec011090a0f9c014814d026e201c3ef810310d9016e0eb801080971f3c20540298052004402e804b00b60fa43ce83711119016e008848510c221741b883eb00b5012e008805d0052012c430837101c9012e16c80110f5e00441ea832507f6012a02ec0670a8e00442a283d500ba264c24283eb00c6045c166889080bb0044242805d00f6203c1f2806280f70044242805d00f60f9406b407b82020b343f7405d87f60044025c04b0d1d016e40181010fb900a6014841905b20044242805d00ce1e7402d83e507d601ec0418101059a200a041c2cd0fb901ee174881680cf0b64032c7af00210176014841905b20fec02dc01107aa0dbc1ae836b12e2075c3d782c905e612fc00b814e809708e411d822f05e6045c2e940418472089c0a5818b01b100a620c82d90022121434783d504720dbc11d8227045e08d44b881d70f5e0e2418481c500520fa419283ef0936016c2e940298022075c184836f08320b644b883890f5e1214014804b07ca0fb402084a1068a016c3d585071039012e20c82d90096127402d404b8efa029c3cf40298022106416c87af00521214025805d07d6126c02d880300c70b3440b405d85b2106411c822f02e216c424e805b10060b3c3ae405b88fa19b2025c01106de106416c8971029a0d7416480430f5e12141f284a108ca020a020c011044e075c184868f046a0dbc20c82d912e20e240e28029069a084406c402988320b640088485029a006c1b7836506ba25c4164804303ae0e2418483410f1a012c02083ed005101060088971029a0dbc1ae841905b20b2402181d70096089c184868f046a0e240e2878d068212b42428239047608bc02d83e708ce126c020405b8022006c1b28029805226b2025c011090a1a3c14b832300f6180a020c5d30a8611f434686928053025406940118022259402d801107d200a416c82c5008221243f382b3020a20c402e806711250106059802900b6004416c82c505661f044ad85ef021204643ea805d0fe6010434c804b0a121f8c3db87f680830f6c3fb87b70081018608487ea80b700441f4802905b20b1402d81e7111a04244b287ea80b7016c00883e9101e204c08483cf064a1f4202dc01107d200a416c82c50a8a045c080888d0fce0bfc03183f712bd004601482d9058a004402d885d00c221840f380e480c30044420805b10ba0eec01482d9058a151c2a182b30f821bfc2d9895b022e046408485ef100620943ee805d02c62194431840f07b217c4030405b8022210401483c900b621841df82b3050e16dc2fb80650256032c1498862819711cc295406580222104014805b10c20acc1df82870b660f242a3854509560ecc1f580e10fba219408281bd1049016e00883e9079200a416c82c50a8e151402d886307660f9c2ac886680970a0c28d895b0bde1a62020c7f306ba150c1b5830f0fc60bf42a587188053012c01480650022151c2a280cb108221741df83c90082227402e878510ca09d42d983b301c30f5c1f283e710c6219c20784a30af10106008882500820fac08287dc8197012c1f480cb106204143f383f701c20fa405a8830819700a403283e90096032c448840f10920efc02e889301da21f419782fd0b6e16e42fb85fb08e2152c28c842708520e8c15c812b034e11443a340ed87d21edc14d88950f5a1e6c4ac87e703a21932070c87d0aa21dea065c0cb0051012e07680290022012c43181170212200c16387dc809703b4014806501c2017402588a308ee0edc08381090fdd041e4ac81cd03c6229c1ed850909460ff42f6813909d60c5c0b2404b820e012a070c0ed0052038408381191071041e2a383ef0f8d03b60148117020e03b4084811912ca1f52076c10707b2019423780ed0bde04544b2805d12b601941db81090fb21fcc09782750e621de40a0879280bb15142a183d30382017208ac9650b0503b603283b707fa14141f981130a2e03b445441138a0a0fcc1fd8506820f) (ReplayFast.packedGroup 6 0xb9405341cf85ee0e4c0d6c33112ca09ec206400d801a0bdc2eb4187830e1a542ba8692830f15cc2b88690830315842b3869482e315842b5869282631584331401b803604c40f2817082ff15ac38f417b8ace15ac39240a984aa02a20bcc255087a08e4065415b8ade15ac37a415787ea140a09ac94f0349012602486008267253c3ba41318a8a25da083c24d052900be13780b9087e094408e8187046600bc1d88107008a079422280c681ab067c20240ab830a0a6a03ec18b01c101e603e868b054201e449f86870aca1a2436c86430ada19743af867d0d4a161c2c880ab01aa061431940d580fa1a2c1508079127e1a1c2b6865d019e18642b286890ebe19f436c86430d4a161c2c885ab0c26098c1c38255097a12d422b855b01aa194c0cb81cf0cbd035603e868b054201e449f86870ada1974067861904c61594344875f0cfa1b6432186a50b0e184c22b855b09c6164405581770b460e1c12a84bd096a083c13281570402197a055c07d0d160a8403c893f0d0e15b432e80cf0c3215943448765035901e603e868b0c4e01e432e856904b215b43448687015618cc06a82a10db2190c11f817703fa05fc13986750b5e13242c4815a81ab0a8436c86430c4e07f40bf867505c60a1a055c07d0d160a8432e85690d121b64321856d0d0e09640bd80ab03ce1862055c2a1072207fc140813106fa19d406a867c80f301f434582a1028a00540678419096a186403c86890aca1a1c19a8675048e00fc06185870b1a162c2c885a10b4e04d4319818904b6194c03182030c8501e603e868b05420e1c36c864301561a1c0c08078815701f4345875f0cfa0a8436c86430d4a161c2c880cf0c32260c3198189026501f6150855d0ac6157c344865d0d0e01f4313824d0316087432980ab0492161c2c8825b019e1862055c06d00e601d4321867d0422135c492827e80fb157c34385630cba1574344838101561864131807d0c66062401482670c8601cc04587870b0e022404685910c26194c064820f043a014c110822303da122c0b940ab819e0a8203ec45b02f201f202ac45900aa260c2bf80aa85431c1c34586850ade15ac2b3865d0d0e1a243af867d0542189c26a818b0196190c3b284b504021d8432942a18d0a159c344856f0cba15ac34387070d160cd43af87030cfa19d401f82db00b503561a280d48537084430441ad84b6194a0adc6a50cf904ce127821d02b6194a03cc24f048a1d7c4b984bd0cfa106425a80790d4a036c2c6858b0b42169c0d68132852b062c10e406189ae0182149c1a112cd0a3e27884ed07650a36221830c85130e4c04a80cc83b70e3c0ed428788761bec36f849d050b13140f2428387060e7c1b084cf09ba181c2cf8312850309040ff8501011509d61c381cc84e30e1c1cf41cd839a0e7a11dc4050199071616d867a80330474110819f029200640e24239823a061c26140af8116153c057423788620eca11ac48f080508be15f831e845b10fc0204227887a1272112c2110ebe020210dc07300ea1b520fbc3cb08260eca0f8c3010979079e22d807c821b043447541e3871e0d0c06a41db85de0cfc19541d992b218ba0ebc49f082212820eac4ef034207b20e8c38b099e137421b842d097a14e411083ff05e20eca0e6c39101a107160c389488147001c00180a2817f0df405f4165870605920e0c24d0b7504fe132813e820f089c08341bb886a0b420dcc1b90101055e10d8156827b09ac1564011802204f20dbc011036d06a60e581ee8327150c3a1406584aa01920b7c2ed0105059e1c6872c82cb0e3c19f839e82c713a4057415b840206a20acc01501a101960c38064815f065c0ea40ab85ba0b5a053c0a711f602bc46f40a7814e02ac478415382e61ccc0b7413992b204e2063c40502e5012600480030091029626c80c681070df403c8082811f023c052415184aa1d24112895d08660eca0a7c3ed12ba10444c0414d88220fbc1d940bf80ea02fa0a0c5670ade1bb2097c265025d04fe10589748273099c0c2840c826f091c1a8412f8416057208bc263013d041e11c8106822b0bb403a81d90aed044e12682110b5904261b3877e80c7092c031405b8672016a083c011029104160088239044e06140a4403b830a00ea081c0af11c103961bc80e481c3092c07041018cda0b7c33240ff84e2248a076c3390732171c1a8407780ee07da072c3990b8e0262070c21104fd035e0fc80db032e1982065c255087a1082059c25511fd020e3528935060d01f608d805502b101ee16e82bc80cf0e2c21e897280cb10f4116406384162412030c24b0332082c0e2405d8332082c13281e880b701d43c8404b828a0342020c18512ad00ee1338990805f061c48d40298496165a00dc1db0325005e1d383ad089500561c387228023005401480111052006c05a88688023006c008868f037a005a00ac0110d1e0f542a28543002a07040de803b005e141426d8971058201043e6804a809f13c4193402f8022075c008868f002a135c0278543005d013e01d80110d1e00540de81c103ae135c4b882e300961eac020c5230a3e20c201dc0110d1e00540de81c1003620b402d84d70076010415f82e31102012c43e852108ee1c4201dc01500221a3c02d84d7003606f4416803b090901064b880108077150c01785110a4222241f3887c805f)) (q (ReplayFast.packedGroup 6 0x3a6011868080a30ddc06185890bc20e642c585a70b1a170c2c3803f0312060401480c7054601442bb85670ac2025c3248077094a077a069c0090f7e00642b0856701a600dc31580290241034e004862c806f150c1c980b9071600dc4b9842d0019031e107821d044210e2053c3cd07a20dd2052c56b0c51025e2b086568063022c06186ac805f10f40d84019806218c4018802f014a031c16d8923012e1d7c3df808100120ddc0188923072a029c00c839906721a9c36280d70d8500662f085890031031e01885610c71029601885670c6d00c61bc8030810702340fd80a4806315ac0188677124600c40898129012e020c01dc03b0c7e035c32740839246044c09480970ebe00c4130839509ea083c3b2817701a60e4c04d85db03de031c02980e902d2072c199853b066212d4175803b023605542d285c90732080c041863c825300c4093c5670cf1044e01880ed8ac219ea018c923006205c4004856b03221efc13481bd0eca0384314865501ae1912018c92301da019c018809789a2067404282110226025a018c2db1246019c07687bf00120e4c3af803102431aa42ca80e4814f026c10780a68063030c2c385890b1e184c2e285e10061044e4d1849109e214ea082c3990bc21624061862c806f093c2a1839304d202e417782bb0716257425e8373085a0aa401b80390bb61052076c567072a002431580c30b0e16242c786130b8a1784076861b072600c615182db06aa0e641758333006103b606280d281cf022c35540c789ea083c0d48604812f093c268808509aa0384108822904bd021e0618628804b0a1c0124077848a0a02032c3c30469010e12e804280b713540bc404f801201e2023c4ef0525011619b818e808702440b1404184de031a01dc0090c49008e1bb80228063098422d855b05aa138c4a5402b848e03b2011c03f00b50066061861e80270b6c32d400b854e049a004c923009e06141268395001201bc005821d03b2034c00c8186801700240378923009e0e54133800b045a034c02280430726025414481e703020614126826704fe039c29781ce80170e54491804f0012002c03781868017051c0c2824d04ce09fc08e8211052a034c02382b28013248c0278185049a04740158009020e018c39b81808013013c0158923072a051c0c2824d04ce09fc08e8009002606dc00540139246013c0c2824d04ce09fc0048214801701940c04009809e00ac4918395028e0934133811d00520a540bc800902be002c4bc8005055a180401180130eb60cb41a080768027099c0c2811d049a04140a481290479002e1338185072604e43ad80128013013c0158923005205e41268395028e0614133827f023a15f401d80f908be0024005800302260ab4144835706ca021c11e8041052205240e480768057248c0278185049a00ac10e81bc8057248c0278395028e06f40c2824d04ce09fc08e8211052a025c0238979000a00ac1568031129a253c20881a50326111a023c267030a0e4c023852f0271044e1338211052a154c4ac83310a5e0ca2020c3ab01f100ae1338185023a09340208105026600aa086c001035a066a027c04f0f7d03ee250849d07fe05ac090846a80cf1584338404f924609a411c818b009e093413f821101f6019c0c0404f924603ec11c8067072a06040c5824d04d209fc1c982ef0682013c0a5810d0a5a0962027c34105de0ebc1d383ff009e0a941f781ba821b052c14e852d064d03ee1ca80d3021a044c19e89230472062c0318395028e093413480fb04fe0604008834f01f9044e491823903160e54089410d872a04340694077826a158430e86490d0601dc32b410d81021ddc491823903160934134827f043a03ec08684010a5a14dc1ff828c821b248c12682390316087413f81f5072a0434037843d05ca1282086c21b06f2248c11c818b0ac218e43248657032e03ac330810d11d103ee4b480fa850f072c2fa81e1065906f62b3856b0d21004600881bd084103ee2ed859b01f5016627b84b2805f15ac31a4019887e0414116804304ce061408e824d017200bc02c823d00321cba0ecc1c104ce15f401d83f10aa6179406940f581ea24f41f58498824304842044013830a04741268012835b10642c040fb8bb603ec144413982be06b2073c24d023a061410e80ab04ce02e414a839301ce04e2009c0410026052209cc39304ce00ec0ec80cc81cf057c09c8328808f093408e80ab04ce02e414a8393030a0acc0af81ad065213c4010894d008e0a1c0a4800701cd06ee0dd82e4854b0bbc24f82b507de013a146c24d01720e4c134828d05430a94195414b85420b9421f849908d60ea4090814b0292011407342b58942075c3ad84c70a710a961528326856706142ed8096855b061408e824d125e010213dc721016a188209cc27b02710a8624f81d708d504d619c85610e09025e133824d0afa00ec09a894f129a025c4c9413584ce047407c857d001604d214dc9850d790a561b584b104790a3617a84b1089a0eca143c28f095e1132140c19700e61d4a139c5610ddd03b61bc80ec837710fc0dd849907fe0eca12cc2ef064e009c4d4423f92f6079a009c013133508ee33386a50c7908e62b5866c84670954266828c83cb1d540f2846a84070b6c33941ff86b224720fec4f909ee0eca0f3c26f047507960d2844c814f) (ReplayFast.packedGroup 6 0x11c04d84cd07660a7c025804d014613740048221043e088c127808100be06cc0c680ef02ea008c145801d003d017e09e818c80330064017c387000500664b980d9009625744b98019092e028c26e800907520a2c111841706c60da400580e3073a0634026805f0372034400e802e80bf0634111821f044214fc02f816108ca07a202fc17500be029200cc0470146012c200849507fe0ecc00c818d01b204941c386df082e14c4041401988020ffc02383b30146012c4b98375031209e4107835b0a62149400c8231082d011e262804706b21072051c76501460362022c3ff0802012c0b3845d098a088c02240a3809612641ff8401070e1b7c4ae84c50a6614c42928221043e088c1d981ed003205cc0058464811b041c06c404b800602ac21d804b014602341c3893f0db2013c056854d029e14fc13a8225015102b61c3839f07220562055c387028a028c04681cc8097028c1c3808d073e0e44241804a811b023424185310dbd02361a2893f0db202340b386df010202a64b1821b005a0134053c8b5022222b2046c08d014e121c0a2893f0319029e05184c5099a14d40eb899308d1028e0518002814b033406840a385c624fc016810a81370dd436f80d8811b133414240078dce1abc00386e080ff0224046807f0c9900a61a2802881331cec03b4097816202b445540938aca19b2048c9630039023e2208236810f0e3c1a18270810b0284033c60d00cd020e1b1839e804f009c0f981fd053101f6002807c80ff0e1c4b98343041e13d43b286c101ba14fa03ec2650332092c2a1838712e6018c0e98987032101ee2ce805080d7045c35b4069916a0464458406780ce02d4081406791fa02c446e405b8332018c132820b09f207ac07781908007000c335401f80ae016c00f405780ae024a02dc09b01a1010e19d80828077081c0fc864a806f0e1c0a8403184de024c07785eb01aa07ca017c02f012601ac0f3402f833e00ea001c06700620e5410c802f0062000c2b7863a806300c400180370085000e1ca80d90eee019c3af824f034e086c001809900de0e342c58069097a169c02d406980d2029201bc03700cd01a60018067072a0cd406c405b896a090c06d8201035d00861118020809f1324027405186fa16f2019c37b0065006e135801a801b02ec006404f868a0a0a024c335014e0a2a007c00f01f101160df83b2808715ac3224037866a000a018c00300ce094c1c6845d0bfa06f2017c5fd071a000a015c2570211008e110860a8027098c272808e80230cb40ff814d12b9001e1bf8425007e030c307807a800b00540a283cb049e0e1c2a18267030a04740e0810d032607c406781b502a6012400282ac8007001c001856b0ced001e2b7800680131354009400786f200c43df800300220024139814109aa0aec00986b10dd61b7409b809109d2001c2c34009800600241ca802300a203b2011c003024d0046018839501b2000c09380ed066e000c1ca80230022161c2d4863f0086193a008c75f0102093c04580110db61b2c0c580cb00ea13a42d685290a6a23ca011c75f0102093c0018107041e1da431f8073008a1892007c123001d004606980e6800703fc0018922800f174428540038012001c01b8003037a15ac3af802f00f20ddc052867f010e004401140038012001c01b87bf0ad6013c0178269017206f43af805b015600ac10884d1010a038409d81430326071c034807f0006028c07986350caa07e4075855480b70ddc322867f01320394008c5870022162a01bc00702e100be19b833902b605ec3af817e8023173408a4007800e00443df8923005e0e540048051009a00dc018405184d21d7c2688211010a038424883470a8100de3af8036808b036c10088e2806f020419b821b072a188c01f8347116500c60048078805f002403c83370ac201441bb81048027094c2688085041a066412f40118012001c03c85670302004415d862b066e0ddc06185870b1616242e685e1073204543404011866e159c1bb80310b12178416d8398800f00441bb8009005e02a426a80070de2013c00983990bc2011401b86d0808b162404c400781961354054825506ee0e540c58107000e013c2d682d9066e14cc1cc82f90bbe178422986130b12184404c80370d9900ce25c8756805f00243df80110262041c134807900fa0ddc2b08649012e09742748091015d00463df804f030202cc1c580cb096a00441bb85670de601d4019804506a60abc3dc85ce8023060405c82690ace09540c5843d072a16b400480b307160d2437b80cb096a016c031802f0022047407a80fc80b71a040b78646800f041c0c5805b09aa02cc1af8255087a089c250873701f60f94115800703c900ee04981e68057066413680b90326047c128844d005500de2ce8589066e0ddc1768075017e155c15883048057083426880df03860a7c049815c805313740e88437085a0a7a00cc53f03da07ac1ff80f68013248c00c8037005200242b585610d7e1c743af8717020200aa014c019006e159c2b5871a8033035c1bc80190052062401b87bf018e00ea06bc037024d034e04581370db500de16d803680a315840e240379246002401b805101a61d7c05280238ad6008c33f40d3806e05c2028c1bd006f248c06987bf003206242b38051006e03a4063802906ee008c32880d70c81))) (q (q (ReplayFast.packedGroup 6 0x17f4337800100221be406186b5127e003a008c003070e17f43378335001f1594380400b80120004338812d0ccd0026000800900da092415d86708013000c15d800b0706135c1088061068a179c0424001800600640018009070e00042fe866f0b0e16442d585650112004400180150996051402e812f07ea268c3364001800600240a28015079600042c585850b0e16442d5811704b61b5c326807f0cde159432283350da6001c104899f0436137c0d084a9003d002633880090006161c2c88021001e000c00cc0cf0c2d003e2c3859100f2003c008c25b0c99003e0018343041e13d429f853d078a003c031813f025e0fac07b8189080d003e27a80030b0e16442d5808903b60042000c5870b22006c000811700f1000600180cf001e0004011400f8032006c2c585cd00060054067875f096a003c34f80510d39003e00780028037000c00d864d0002162c2d385870b22033c03b84b5002a096c011c6a10abe1a8a00dc003071e000412281a70b16169c00c820f068613d429e853f096a0f1400d8385004a0da41b682ef05ea1d3410d81450eca01bc2188191027a065410081aa80370d0c10784f50a7e14f41e28265034e00f41a184f50a7e14f41e2805900360b9c0b2401b802e001427040198cde024c000c0030032000400d8023071e0cfc1778009004b083c27a82a10a7d008e03c80030b0e1644010c0cf022e185a00dc02100f200042c585cd0b0e16440018033022e006a010c1a70102000c10d80190042041c10781e3068600b402688b3016a22c2010c0010013157433740018032162c2c28001001219c2008c38f041e0d0c27a832b131207fc1b680108013069c04080030436051400a824f127e002419a8387086e10b44cf84df0cde26040d084a9040a007c1a5802d009a22dc28788b2803f000c1278145086e0e1c216898104ca0e3c00f8333016e02243c18330803f0e3c1938965004e0a72000c01904ca000c122858b0b4e161c2c883830ce2150c0a28015049e24fc0048335083210b425a866f040a01cc0d581af032a033c00f838f05de000411e837300720aa200fc0db00d61a5a00cc0190c99006e067869c8033000c2c38591019e096c30b4017802e158c3384017803215a433740118a7a0a6c29f400d8d5224fc32240078016000c003866f0c4624fc049400b8cde15743384007800619bc2ae867102560aac026803f000e164c33780c50b56022408b825b0c9a01e42a18383071e0bbc19f81db02ca13e427b80d1028a00540fb806506e602f428f8744800f1624061400580361b6410d8081000a1b8c36a869d0df209141bf80c104c6161c3b68591001500160048005000e003437386e10d360154363400d8d4a162c2e685870b220df400a84b50eae002e30b807900fe16aa003c505001500162828549001a0df41c386a50b0e162c2c885cd000e25041198255006e1d2400284b50d3602643ab80c90b5619343728053011213cc0778343002217aa003c6d90012001c0a28015002e1334016804d12c6101c05340078012001a00dc0cf0035007636986a50df1006e32c8019801215b4336400f801e098c03c8659013e00543af8593096a01ec333400f8482081c03c85690056158c0c18671001219ba006c671001718f436c866e8013002400183870016007400a8535028a13144d1893f066a01342948533085a1064112875f049e033c36c804b0a860124048801b071e003413b8291003209f4007859880330fe400c82970139003e012803501e2003a00ec00b0012000c36c821280330134040821b005a025c459400b8032008c0018029003e00741ce800a803b002400183870096123c1ff849512ba087c010400b8032008c014801f0012000c36c808105c624fc02683870096129c2a0853f099a0a2c017895d0442178c00e839b01a200c4147800b012a08fa018c157021d00be00c853f094e124c4d183f508d100a600c80230012000c171893f0db205140678015086e10b424784c507660e7429f84f10035008e00184cf068a13742478540803f006400186d901020e74171893f009a00c424a817d04f500660148009000624fc36c8019068a008c067803b0102086c00f4029809610ec022849680470344004800300320d14043893f0db20cd400dc081009a0284306821b005a22aa00cc0090006021c36c8387073e0e44050804f0102019a004c019086e10b40018023003600a414f8009042e00ba018c02d043601a2011c01b003210b421e843b00e21d94068401b800600a41c38019086e10b414f843d08760024025839104da0204026801b091e0ffc038897f073e268c04885310a6e068c25981d5097a03dc11180408037006421d8003001200a404080cf087a006c0be818d0436013401688ae8037011c0018019087610f402680090052020421b842d053e012c011849f045e024400d839d0a71006e01180b9003210dc216829f0096150c262854d1346006c091803080470064004843d12c6000c21d804d005202041368391070e10dc216829f0096124c1cf816d063e007401181e102c20332011c22304da008c02b8174808f000c00c8009005210dc216829f005f14fc1a180790a7612d429f83330c7a05bc333401f809a00b44584019803224fc04640198096006419a8045092e0b8c06c4019803200bc4ae40198032) (ReplayFast.packedGroup 2 0x1bc00780058ebe0012007c00b00de0024000800f003a0dfc045863c801f002c0378617000f001c332400b8016002431e400b80021acc33840098012185c005826300060e1c2fe866f002a132c0a28001001e01d409b80bf0026010c3268011066a01bc047805b0d6d0046001802d127e01f2007c003070e)) (q (ReplayFast.packedGroup 1 0x2c002833501250016001800b0c2e00140038003001600140078015028a002400081dd003a11b41bf80c301160032002c0170009003e001800b002e) (ReplayFast.packedGroup 0 0x1002e1962000c003019e0004004800b000a1d7c11d40058cde)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16568 : (runProg 6 (evenMask 217) (s16568,get4 s16568 0) p16568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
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
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h4 h12 h20 h64 h72 h76 h78 h80 h84 h100 h103 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u3 := (R u20 (R u12 (R u4 Z149 4) 12) 20)
  have u2 := (R u20 (R u12 (R u4 Z155 4) 12) 20)
  have u8 := (R u20 (R u12 (R u4 Z158 4) 12) 20)
  have u36 := (R u20 (R u12 (R u4 Z161 4) 12) 20)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z4009 u8 8) u36 36) u72 72) u100 100)
  have u81 := (R (R (R (R Z4010 u8 8) u36 36) u72 72) u100 100)
  have u33 := (R (R (R (R Z4011 u8 8) u36 36) u72 72) u100 100)
  have u97 := (R (R (R (R Z4012 u8 8) u36 36) u72 72) u100 100)
  have u14 := (R (R (R (R (R Z4758 u8 8) u36 36) u72 72) u78 78) u100 100)
  have u39 := (R (R (R (R (R Z4860 u8 8) u36 36) u72 72) u100 100) u103 103)
  have u63 := (R (R (R (R (R Z4867 u8 8) u36 36) u72 72) u100 100) u127 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s16568 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),Z6458,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33)⟩,(R u20 (R u12 Z1427 12) 20),Z2665,Z3847⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z6636,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,Z1712,(R u64 Z2858 64),(R (R Z4886 u8 8) u72 72)⟩,⟨⟨(R u20 (R u4 Z995 4) 20),Z7489,(R u20 (R u4 Z995 4) 20),(R u20 (R u4 Z995 4) 20)⟩,Z2152,(R Z3050 u127 127),(R (R Z5770 u36 36) u100 100)⟩,⟨(R u20 Z1214 20),(R u45 (R u14 Z2339 14) 45),Z3373,Z6192⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6496,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u93 Z1485 93),Z2744,(R (R Z4802 u8 8) u72 72)⟩,⟨⟨(R Z561 u76 76),Z6690,(R Z561 u76 76),(R Z561 u76 76)⟩,(R (R Z1817 u97 97) u103 103),(R Z2892 u128 128),(R (R Z5273 u36 36) u100 100)⟩,⟨⟨(R u93 Z1077 93),Z7543,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2223,(R u64 Z3070 64),Z5840⟩,⟨(R u93 Z1293 93),(R u49 Z2490 49),Z3531,Z6250⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),Z6536,(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,(R u29 (R u14 Z1503 14) 29),Z2777,(R (R Z4831 u8 8) u72 72)⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z6954,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,Z1963,Z2970,Z5503⟩,⟨⟨Z1133,Z7844,Z1133,Z1133⟩,Z2271,(R Z3104 u128 128),Z6074⟩,⟨Z1353,(R u49 Z2530 49),Z3649,Z6370⟩⟩,⟨⟨⟨(R (R Z350 u72 72) u103 103),Z6584,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,(R u63 (R u29 Z1568 29) 63),(R (R Z2834 u103 103) u127 127),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z7181,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,(R (R Z2056 u8 8) u36 36),Z2997,(R (R Z5708 u36 36) u100 100)⟩,⟨Z1180,(R u109 Z2318 109),(R u64 (R u63 Z3267 63) 64),Z6130⟩,⟨Z1394,(R u49 Z2589 49),Z3759,Z6422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6466,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u20 (R u12 Z1433 12) 20),(R (R Z2678 u84 84) u100 100),Z3856⟩,⟨⟨Z512,Z6648,Z512,Z512⟩,(R (R (R Z1736 u2 2) u33 33) u36 36),Z2872,(R (R Z4891 u8 8) u72 72)⟩,⟨⟨(R u20 (R u4 Z999 4) 20),Z7495,(R u20 (R u4 Z999 4) 20),(R u20 (R u4 Z999 4) 20)⟩,Z2176,Z3054,(R (R Z5777 u36 36) u100 100)⟩,⟨Z1236,(R u109 Z2360 109),Z3452,Z6204⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6504,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u93 Z1489 93),Z2756,(R (R Z4809 u8 8) u72 72)⟩,⟨⟨(R u12 Z569 12),Z6704,(R u12 Z569 12),(R u12 Z569 12)⟩,(R (R Z1920 u97 97) u103 103),(R u113 Z2927 113),(R (R Z5433 u36 36) u100 100)⟩,⟨⟨(R Z1091 u81 81),Z7571,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z2237,Z3082,Z6030⟩,⟨Z1328,(R u113 Z2507 113),Z3572,Z6268⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),Z6548,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,(R u29 (R u14 Z1510 14) 29),Z2782,(R (R Z4836 u8 8) u72 72)⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z6972,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,Z1974,Z2976,(R (R Z5544 u36 36) u100 100)⟩,⟨Z1143,(R Z2291 u76 76),Z3158,Z6082⟩,⟨Z1358,(R u113 Z2552 113),Z3691,Z6382⟩⟩,⟨⟨⟨(R u65 Z440 65),Z6604,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u93 Z1582 93),(R (R Z2838 u103 103) u127 127),(R (R (R (R Z4862 u8 8) u36 36) u72 72) u100 100)⟩,⟨⟨Z936,Z7215,Z936,Z936⟩,(R (R Z2082 u72 72) u100 100),(R u63 Z3018 63),(R (R Z5715 u36 36) u100 100)⟩,⟨Z1186,(R u109 Z2322 109),(R u64 (R u63 Z3271 63) 64),Z6146⟩,⟨Z1407,(R u113 Z2604 113),Z3767,Z6430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z6474,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1452,(R u113 Z2708 113),Z3875⟩,⟨⟨(R u12 Z522 12),Z6660,(R u12 Z522 12),(R u12 Z522 12)⟩,(R Z1763 u97 97),Z2879,(R (R Z4898 u8 8) u72 72)⟩,⟨⟨(R u20 (R u4 Z1005 4) 20),Z7514,(R u20 (R u4 Z1005 4) 20),(R u20 (R u4 Z1005 4) 20)⟩,Z2184,(R u64 Z3059 64),(R (R Z5783 u36 36) u100 100)⟩,⟨(R (R Z1250 u72 72) u84 84),(R u109 Z2412 109),Z3460,Z6214⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6512,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u93 Z1493 93),Z2768,(R (R Z4817 u8 8) u72 72)⟩,⟨⟨(R u12 (R u4 Z580 4) 12),Z6906,(R u12 (R u4 Z580 4) 12),(R u12 (R u4 Z580 4) 12)⟩,Z1931,(R u113 Z2939 113),Z5455⟩,⟨⟨Z1114,Z7636,Z1114,Z1114⟩,Z2241,Z3092,Z6052⟩,⟨Z1335,(R u113 Z2515 113),Z3620,Z6278⟩⟩,⟨⟨⟨(R (R Z299 u72 72) u78 78),Z6556,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,(R u93 Z1531 93),Z2786,(R (R Z4842 u8 8) u72 72)⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),Z6979,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,(R u39 Z1987 39),Z2985,Z5601⟩,⟨Z1155,(R u45 Z2299 45),(R Z3206 u128 128),Z6092⟩,⟨Z1380,(R u113 Z2556 113),Z3716,Z6404⟩⟩,⟨⟨⟨(R u14 Z465 14),Z6612,(R u14 Z465 14),(R u14 Z465 14)⟩,Z1606,(R u64 Z2842 64),(R (R (R (R Z4866 u8 8) u36 36) u72 72) u100 100)⟩,⟨⟨Z981,Z7240,Z981,Z981⟩,(R u109 Z2115 109),Z3033,Z5732⟩,⟨Z1196,(R u109 Z2326 109),(R u64 Z3276 64),Z6156⟩,⟨Z1411,(R u113 Z2614 113),Z3795,Z6438⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z6484,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1465 u76 76) u84 84),Z2734,(R (R Z4778 u8 8) u72 72)⟩,⟨⟨Z556,Z6676,Z556,Z556⟩,(R (R (R Z1812 u97 97) u100 100) u103 103),(R Z2888 u128 128),(R (R Z5248 u36 36) u100 100)⟩,⟨⟨(R u20 (R u4 Z1009 4) 20),Z7539,(R u20 (R u4 Z1009 4) 20),(R u20 (R u4 Z1009 4) 20)⟩,Z2197,(R u64 Z3064 64),Z5800⟩,⟨(R u93 Z1281 93),(R (R Z2457 u16 16) u47 47),Z3465,Z6238⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6520,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u93 Z1497 93),Z2773,(R (R Z4824 u8 8) u72 72)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6947,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1943,Z2965,(R (R Z5469 u36 36) u100 100)⟩,⟨⟨Z1124,Z7789,Z1124,Z1124⟩,(R u12 Z2255 12),(R Z3099 u128 128),Z6060⟩,⟨Z1345,(R u49 Z2524 49),Z3637,Z6354⟩⟩,⟨⟨⟨Z343,Z6572,Z343,Z343⟩,(R u63 (R u29 Z1557 29) 63),(R u39 Z2797 39),(R (R (R (R Z4849 u8 8) u36 36) u72 72) u100 100)⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z7087,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,Z2030,Z2991,(R (R Z5613 u36 36) u100 100)⟩,⟨Z1172,(R u109 Z2314 109),(R u64 (R u63 Z3216 63) 64),Z6120⟩,⟨Z1390,(R u49 Z2576 49),Z3737,Z6412⟩⟩,⟨⟨⟨(R u14 Z478 14),Z6624,(R u14 Z478 14),(R u14 Z478 14)⟩,(R u80 Z1640 80),Z2852,(R (R Z4873 u8 8) u72 72)⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z7321,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,(R u109 Z2128 109),Z3045,(R (R Z5754 u36 36) u100 100)⟩,⟨(R u20 Z1202 20),(R u45 (R u14 Z2333 14) 45),Z3318,Z6184⟩,⟨(R u20 (R u12 Z1421 12) 20),Z2626,Z3814,Z6450⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6460,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u20 Z1428 20),(R Z2675 u100 100),Z3848⟩,⟨⟨(R Z509 u76 76),Z6638,(R Z509 u76 76),(R Z509 u76 76)⟩,(R (R Z1733 u33 33) u36 36),Z2867,(R (R Z4887 u8 8) u72 72)⟩,⟨⟨(R u20 Z996 20),Z7490,(R u20 Z996 20),(R u20 Z996 20)⟩,Z2156,(R Z3051 u127 127),(R (R Z5771 u36 36) u100 100)⟩,⟨(R u20 Z1219 20),(R u109 Z2356 109),Z3375,Z6198⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6498,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u93 Z1486 93),Z2749,(R (R (R (R Z4803 u8 8) u36 36) u72 72) u100 100)⟩,⟨⟨(R Z562 u76 76),Z6692,(R Z562 u76 76),(R Z562 u76 76)⟩,(R u45 (R u39 Z1873 39) 45),(R u49 Z2895 49),(R (R Z5275 u36 36) u100 100)⟩,⟨⟨(R u93 Z1082 93),Z7544,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2224,(R u64 Z3071 64),Z5847⟩,⟨(R u93 Z1299 93),(R u49 Z2492 49),Z3536,Z6256⟩⟩,⟨⟨⟨Z283,Z6540,Z283,Z283⟩,(R u29 Z1505 29),Z2778,(R (R Z4832 u8 8) u72 72)⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z6959,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,Z1969,Z2972,Z5514⟩,⟨Z1134,Z2274,(R u109 (R u93 Z3141 93) 109),Z6076⟩,⟨Z1355,(R u113 Z2549 113),Z3675,Z6372⟩⟩,⟨⟨⟨(R (R Z351 u72 72) u103 103),Z6588,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,(R u63 (R u29 Z1569 29) 63),(R Z2835 u127 127),(R (R Z4857 u8 8) u72 72)⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z7204,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,Z2070,Z2999,(R (R Z5710 u36 36) u100 100)⟩,⟨Z1181,(R u109 Z2319 109),(R u64 (R u63 Z3268 63) 64),Z6132⟩,⟨Z1395,(R u49 Z2591 49),Z3762,Z6424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6468,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1440,(R (R Z2679 u84 84) u100 100),Z3861⟩,⟨⟨(R u12 Z516 12),Z6654,(R u12 Z516 12),(R u12 Z516 12)⟩,(R (R Z1759 u97 97) u100 100),Z2873,(R (R Z4892 u8 8) u72 72)⟩,⟨⟨(R u20 (R u4 Z1001 4) 20),Z7504,(R u20 (R u4 Z1001 4) 20),(R u20 (R u4 Z1001 4) 20)⟩,Z2177,Z3055,(R (R Z5779 u36 36) u100 100)⟩,⟨Z1242,(R u109 Z2361 109),Z3454,Z6208⟩⟩,⟨⟨⟨(R Z139 u68 68),Z6506,(R Z139 u68 68),(R Z139 u68 68)⟩,(R u93 Z1490 93),Z2757,(R (R Z4810 u8 8) u72 72)⟩,⟨⟨(R u12 (R u4 Z573 4) 12),Z6901,(R u12 (R u4 Z573 4) 12),(R u12 (R u4 Z573 4) 12)⟩,Z1924,(R u113 Z2928 113),Z5434⟩,⟨⟨Z1095,Z7572,Z1095,Z1095⟩,Z2238,Z3086,Z6032⟩,⟨Z1330,(R u113 Z2508 113),Z3575,Z6270⟩⟩,⟨⟨⟨(R Z296 u72 72),Z6550,(R Z296 u72 72),(R Z296 u72 72)⟩,(R u93 Z1527 93),Z2783,(R (R Z4838 u8 8) u72 72)⟩,⟨⟨(R u80 Z755 80),Z6973,(R u80 Z755 80),(R u80 Z755 80)⟩,Z1975,Z2979,Z5589⟩,⟨Z1145,(R (R Z2292 u76 76) u100 100),(R u64 Z3169 64),Z6084⟩,⟨Z1359,(R u113 Z2553 113),Z3708,Z6386⟩⟩,⟨⟨⟨Z455,Z6606,Z455,Z455⟩,(R u93 Z1590 93),(R (R Z2839 u103 103) u127 127),(R (R (R (R Z4863 u8 8) u36 36) u72 72) u100 100)⟩,⟨⟨(R u20 Z941 20),Z7221,(R u20 Z941 20),(R u20 Z941 20)⟩,Z2083,Z3023,Z5718⟩,⟨Z1187,(R u109 Z2323 109),(R u64 (R u63 Z3272 63) 64),Z6148⟩,⟨Z1408,(R u113 Z2605 113),Z3773,Z6432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z6476,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1460 u76 76) u84 84),(R u113 Z2713 113),Z3880⟩,⟨⟨Z550,Z6664,Z550,Z550⟩,Z1765,Z2882,(R (R Z4899 u8 8) u72 72)⟩,⟨⟨(R u20 (R u4 Z1006 4) 20),Z7516,(R u20 (R u4 Z1006 4) 20),(R u20 (R u4 Z1006 4) 20)⟩,Z2185,Z3060,(R (R Z5784 u36 36) u100 100)⟩,⟨(R (R Z1252 u72 72) u84 84),(R u109 Z2421 109),Z3462,Z6218⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6514,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u93 Z1494 93),Z2769,(R (R Z4820 u8 8) u72 72)⟩,⟨⟨(R u12 Z581 12),Z6910,(R u12 Z581 12),(R u12 Z581 12)⟩,Z1936,Z2942,(R (R Z5464 u36 36) u100 100)⟩,⟨⟨Z1117,Z7637,Z1117,Z1117⟩,Z2242,Z3093,Z6054⟩,⟨Z1336,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3632,Z6280⟩⟩,⟨⟨⟨Z300,Z6560,Z300,Z300⟩,(R u93 Z1533 93),Z2787,(R (R Z4843 u8 8) u72 72)⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z6986,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,(R u39 Z1996 39),Z2986,(R (R Z5608 u36 36) u100 100)⟩,⟨Z1167,(R u45 Z2306 45),(R Z3207 u128 128),Z6102⟩,⟨Z1381,(R u113 Z2557 113),Z3719,Z6406⟩⟩,⟨⟨⟨(R u14 (R u12 Z471 12) 14),Z6614,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,(R Z1627 u16 16),Z2843,(R (R Z4869 u8 8) u72 72)⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z7276,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,(R u109 Z2116 109),Z3034,Z5735⟩,⟨Z1198,(R u109 Z2328 109),(R u64 Z3278 64),Z6160⟩,⟨Z1412,(R u113 Z2615 113),Z3799,Z6440⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z6486,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u29 Z1473 29),Z2737,(R (R Z4781 u8 8) u72 72)⟩,⟨⟨Z557,Z6680,Z557,Z557⟩,(R (R (R Z1813 u97 97) u100 100) u103 103),Z2889,(R (R Z5258 u36 36) u100 100)⟩,⟨⟨(R u29 Z1044 29),Z7540,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2198,Z3066,Z5811⟩,⟨(R u93 Z1286 93),(R u80 Z2470 80),Z3498,Z6242⟩⟩,⟨⟨⟨Z247,Z6524,Z247,Z247⟩,(R u93 Z1498 93),Z2774,(R (R Z4827 u8 8) u72 72)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6948,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1946,Z2967,Z5474⟩,⟨⟨Z1125,Z7810,Z1125,Z1125⟩,(R u12 Z2258 12),(R Z3100 u128 128),Z6066⟩,⟨Z1347,(R u49 Z2525 49),Z3639,Z6358⟩⟩,⟨⟨⟨(R Z347 u72 72),Z6578,(R Z347 u72 72),(R Z347 u72 72)⟩,(R u29 Z1565 29),(R u63 (R u39 Z2807 39) 63),(R (R Z4850 u8 8) u72 72)⟩,⟨⟨(R u20 Z894 20),Z7165,(R u20 Z894 20),(R u20 Z894 20)⟩,(R u39 Z2032 39),Z2993,Z5618⟩,⟨Z1175,(R u109 Z2315 109),(R u63 (R (R Z3237 u47 47) u61 61) 63),Z6122⟩,⟨Z1391,(R u49 Z2577 49),Z3741,Z6414⟩⟩,⟨⟨⟨Z495,Z6630,Z495,Z495⟩,Z1643,Z2853,(R (R Z4874 u8 8) u72 72)⟩,⟨⟨(R Z988 u81 81),Z7345,(R Z988 u81 81),(R Z988 u81 81)⟩,Z2136,(R Z3046 u127 127),(R (R Z5756 u36 36) u100 100)⟩,⟨Z1203,(R u45 Z2335 45),Z3326,Z6186⟩,⟨(R u12 Z1423 12),Z2628,Z3823,Z6452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6462,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u12 Z1429 12),(R Z2676 u84 84),Z3850⟩,⟨⟨(R Z510 u78 78),Z6640,(R Z510 u78 78),(R Z510 u78 78)⟩,(R (R (R Z1734 u2 2) u33 33) u36 36),Z2869,(R (R Z4889 u8 8) u72 72)⟩,⟨⟨(R u20 (R u4 Z997 4) 20),Z7493,(R u20 (R u4 Z997 4) 20),(R u20 (R u4 Z997 4) 20)⟩,Z2158,Z3052,(R (R Z5772 u36 36) u100 100)⟩,⟨Z1229,(R u109 Z2357 109),Z3434,Z6200⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6500,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u93 Z1487 93),Z2750,(R (R Z4804 u8 8) u72 72)⟩,⟨⟨(R Z563 u76 76),Z6694,(R Z563 u76 76),(R Z563 u76 76)⟩,(R u109 Z1905 109),(R u49 Z2901 49),Z5422⟩,⟨⟨(R u93 Z1083 93),Z7559,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2225,Z3080,Z5857⟩,⟨(R Z1304 u81 81),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3542,Z6258⟩⟩,⟨⟨⟨Z292,Z6544,Z292,Z292⟩,(R u29 (R u14 Z1506 14) 29),Z2780,(R (R Z4834 u8 8) u72 72)⟩,⟨⟨Z724,Z6965,Z724,Z724⟩,Z1971,Z2973,Z5525⟩,⟨Z1140,Z2280,(R u109 (R u93 Z3150 93) 109),Z6078⟩,⟨Z1356,(R u113 Z2550 113),Z3680,Z6374⟩⟩,⟨⟨⟨(R Z352 u103 103),Z6592,(R Z352 u103 103),(R Z352 u103 103)⟩,(R u93 Z1580 93),(R Z2836 u103 103),(R (R (R (R Z4859 u8 8) u36 36) u72 72) u100 100)⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z7207,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,(R (R (R Z2078 u72 72) u100 100) u103 103),(R u63 Z3005 63),(R (R Z5711 u36 36) u100 100)⟩,⟨Z1183,(R u109 Z2320 109),(R u64 (R u63 Z3269 63) 64),Z6138⟩,⟨Z1396,(R u113 Z2602 113),Z3763,Z6426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6470,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1443,(R (R Z2680 u84 84) u100 100),Z3866⟩,⟨⟨(R u12 Z518 12),Z6656,(R u12 Z518 12),(R u12 Z518 12)⟩,(R (R Z1761 u97 97) u100 100),Z2876,(R (R Z4894 u8 8) u72 72)⟩,⟨⟨(R u20 Z1002 20),Z7505,(R u20 Z1002 20),(R u20 Z1002 20)⟩,Z2178,(R u64 Z3057 64),(R (R Z5780 u36 36) u100 100)⟩,⟨(R (R Z1248 u72 72) u84 84),(R u109 Z2363 109),Z3455,Z6210⟩⟩,⟨⟨⟨Z194,Z6508,Z194,Z194⟩,(R u93 Z1491 93),Z2762,(R (R Z4811 u8 8) u72 72)⟩,⟨⟨(R u12 (R u4 Z574 4) 12),Z6903,(R u12 (R u4 Z574 4) 12),(R u12 (R u4 Z574 4) 12)⟩,Z1925,(R u113 Z2933 113),Z5440⟩,⟨⟨Z1107,Z7582,Z1107,Z1107⟩,Z2239,Z3087,Z6046⟩,⟨Z1332,(R u113 Z2511 113),Z3614,Z6272⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u78 78),Z6552,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,(R u93 Z1528 93),Z2784,(R (R (R (R Z4839 u8 8) u36 36) u72 72) u100 100)⟩,⟨⟨Z776,Z6975,Z776,Z776⟩,(R u39 Z1983 39),Z2983,Z5591⟩,⟨Z1146,(R (R Z2293 u76 76) u100 100),Z3202,Z6086⟩,⟨Z1360,(R u113 Z2554 113),Z3710,Z6394⟩⟩,⟨⟨⟨Z459,Z6608,Z459,Z459⟩,(R u93 Z1591 93),Z2840,(R (R (R (R Z4864 u8 8) u36 36) u72 72) u100 100)⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z7227,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,(R u45 Z2084 45),Z3028,Z5722⟩,⟨Z1193,(R u109 Z2324 109),(R u64 (R u63 Z3273 63) 64),Z6150⟩,⟨Z1409,(R u113 Z2612 113),Z3793,Z6434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z6478,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1463 u76 76) u84 84),(R u113 Z2720 113),Z3881⟩,⟨⟨Z551,Z6668,Z551,Z551⟩,(R (R (R Z1789 u3 3) u33 33) u36 36),Z2885,(R (R Z4901 u8 8) u72 72)⟩,⟨⟨(R u20 Z1007 20),Z7523,(R u20 Z1007 20),(R u20 Z1007 20)⟩,Z2187,Z3061,(R (R Z5786 u36 36) u100 100)⟩,⟨Z1254,Z2435,Z3463,Z6220⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6516,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u93 Z1495 93),Z2770,(R (R Z4822 u8 8) u72 72)⟩,⟨⟨(R u12 (R u4 Z585 4) 12),Z6911,(R u12 (R u4 Z585 4) 12),(R u12 (R u4 Z585 4) 12)⟩,Z1937,Z2946,(R (R Z5466 u36 36) u100 100)⟩,⟨⟨Z1119,Z7680,Z1119,Z1119⟩,(R u12 Z2246 12),Z3094,Z6056⟩,⟨Z1337,Z2522,Z3633,Z6288⟩⟩,⟨⟨⟨(R u39 Z320 39),Z6564,(R u39 Z320 39),(R u39 Z320 39)⟩,(R u93 Z1535 93),(R u63 (R u39 Z2795 39) 63),(R (R Z4845 u8 8) u72 72)⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z7022,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,(R (R u39 Z1998 39) u47 47),Z2987,(R (R Z5610 u36 36) u100 100)⟩,⟨Z1169,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R Z3208 u128 128),Z6114⟩,⟨Z1383,(R u113 Z2558 113),Z3733,Z6408⟩⟩,⟨⟨⟨(R u14 (R u12 Z472 12) 14),Z6616,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,Z1637,(R u64 Z2845 64),(R (R Z4870 u8 8) u72 72)⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z7285,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,(R u109 Z2121 109),Z3035,Z5739⟩,⟨Z1200,(R u45 Z2330 45),(R u64 Z3281 64),Z6178⟩,⟨Z1413,(R u113 Z2616 113),Z3811,Z6442⟩⟩⟩,⟨⟨⟨⟨(R Z87 u68 68),Z6488,(R Z87 u68 68),(R Z87 u68 68)⟩,(R u29 Z1477 29),Z2742,(R (R Z4782 u8 8) u72 72)⟩,⟨⟨(R Z559 u76 76),Z6682,(R Z559 u76 76),(R Z559 u76 76)⟩,(R (R (R Z1814 u97 97) u100 100) u103 103),(R Z2890 u128 128),(R (R Z5270 u36 36) u100 100)⟩,⟨⟨(R u93 Z1070 93),Z7541,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2209,Z3067,Z5812⟩,⟨(R u93 Z1287 93),(R u80 Z2479 80),Z3500,Z6246⟩⟩,⟨⟨⟨(R u14 Z255 14),Z6528,(R u14 Z255 14),(R u14 Z255 14)⟩,(R u93 Z1499 93),Z2775,(R (R (R (R Z4828 u8 8) u36 36) u72 72) u100 100)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6951,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1948,Z2968,Z5475⟩,⟨⟨Z1128,Z7825,Z1128,Z1128⟩,(R u12 Z2261 12),(R Z3101 u128 128),Z6068⟩,⟨Z1348,(R u49 Z2527 49),Z3642,Z6366⟩⟩,⟨⟨⟨(R (R Z348 u72 72) u103 103),Z6580,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,(R u63 (R u29 Z1566 29) 63),Z2817,(R (R Z4853 u8 8) u72 72)⟩,⟨⟨Z926,Z7177,Z926,Z926⟩,(R u39 Z2033 39),Z2994,Z5654⟩,⟨Z1178,(R u109 Z2316 109),(R u64 (R u63 Z3265 63) 64),Z6124⟩,⟨Z1392,(R u49 Z2578 49),Z3756,Z6416⟩⟩,⟨⟨⟨(R (R Z506 u76 76) u78 78),Z6632,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,(R u80 Z1649 80),Z2856,(R (R Z4883 u8 8) u72 72)⟩,⟨⟨(R u20 (R u4 Z992 4) 20),Z7346,(R u20 (R u4 Z992 4) 20),(R u20 (R u4 Z992 4) 20)⟩,Z2150,(R Z3047 u127 127),(R (R Z5757 u36 36) u100 100)⟩,⟨(R u20 Z1206 20),(R u45 (R u14 Z2336 14) 45),Z3333,Z6188⟩,⟨(R u20 Z1424 20),(R Z2649 u36 36),Z3830,Z6454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6464,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u20 (R u12 Z1430 12) 20),(R (R Z2677 u84 84) u100 100),Z3854⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z6644,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,(R (R (R Z1735 u2 2) u33 33) u36 36),Z2870,(R (R Z4890 u8 8) u72 72)⟩,⟨⟨(R u20 Z998 20),Z7494,(R u20 Z998 20),(R u20 Z998 20)⟩,Z2159,(R u64 Z3053 64),(R (R Z5774 u36 36) u100 100)⟩,⟨Z1231,(R u109 Z2358 109),Z3451,Z6202⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6502,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u93 Z1488 93),Z2755,(R (R Z4807 u8 8) u72 72)⟩,⟨⟨(R u12 (R u4 Z567 4) 12),Z6696,(R u12 (R u4 Z567 4) 12),(R u12 (R u4 Z567 4) 12)⟩,(R u109 Z1917 109),(R u113 Z2921 113),Z5424⟩,⟨⟨(R u93 Z1088 93),Z7567,(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z2236,Z3081,Z5869⟩,⟨Z1307,(R u113 Z2506 113),Z3566,Z6262⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),Z6546,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,(R u29 (R u14 Z1508 14) 29),Z2781,(R (R Z4835 u8 8) u72 72)⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z6971,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,Z1972,Z2975,(R (R Z5532 u36 36) u100 100)⟩,⟨Z1142,(R (R Z2290 u76 76) u100 100),(R u109 (R u93 Z3151 93) 109),Z6080⟩,⟨Z1357,(R u113 Z2551 113),Z3684,Z6378⟩⟩,⟨⟨⟨(R u65 Z434 65),Z6596,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u93 Z1581 93),(R (R Z2837 u103 103) u127 127),(R (R (R (R Z4861 u8 8) u36 36) u72 72) u100 100)⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z7210,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,(R (R (R Z2079 u72 72) u100 100) u103 103),(R u63 Z3011 63),(R (R Z5713 u36 36) u100 100)⟩,⟨Z1184,(R u109 Z2321 109),(R u64 (R u63 Z3270 63) 64),Z6140⟩,⟨Z1406,(R u113 Z2603 113),Z3765,Z6428⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6472,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1446,(R u49 Z2682 49),Z3868⟩,⟨⟨(R u12 Z519 12),Z6658,(R u12 Z519 12),(R u12 Z519 12)⟩,(R (R Z1762 u97 97) u100 100),Z2878,(R (R Z4895 u8 8) u72 72)⟩,⟨⟨(R u20 (R u4 Z1003 4) 20),Z7506,(R u20 (R u4 Z1003 4) 20),(R u20 (R u4 Z1003 4) 20)⟩,Z2183,(R u64 Z3058 64),(R (R Z5781 u36 36) u100 100)⟩,⟨(R Z1249 u84 84),(R u109 Z2409 109),Z3458,Z6212⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6510,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u93 Z1492 93),Z2764,(R (R Z4815 u8 8) u72 72)⟩,⟨⟨(R u12 (R u4 Z579 4) 12),Z6905,(R u12 (R u4 Z579 4) 12),(R u12 (R u4 Z579 4) 12)⟩,Z1928,(R u113 Z2934 113),(R (R Z5454 u36 36) u100 100)⟩,⟨⟨Z1111,Z7625,Z1111,Z1111⟩,Z2240,Z3088,Z6050⟩,⟨Z1333,(R u113 Z2512 113),Z3615,Z6274⟩⟩,⟨⟨⟨(R Z298 u78 78),Z6554,(R Z298 u78 78),(R Z298 u78 78)⟩,(R u93 Z1530 93),Z2785,(R (R Z4840 u8 8) u72 72)⟩,⟨⟨(R u80 Z813 80),Z6976,(R u80 Z813 80),(R u80 Z813 80)⟩,(R u39 Z1984 39),Z2984,(R (R Z5598 u36 36) u100 100)⟩,⟨Z1148,(R (R Z2294 u76 76) u100 100),(R Z3205 u128 128),Z6088⟩,⟨Z1370,(R u113 Z2555 113),Z3715,Z6402⟩⟩,⟨⟨⟨(R u14 (R u12 Z460 12) 14),Z6610,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,(R u93 Z1593 93),Z2841,(R (R (R (R Z4865 u8 8) u36 36) u72 72) u100 100)⟩,⟨⟨Z980,Z7231,Z980,Z980⟩,(R u109 Z2110 109),Z3029,Z5723⟩,⟨Z1195,(R u109 Z2325 109),(R u64 (R u63 Z3274 63) 64),Z6152⟩,⟨Z1410,(R u113 Z2613 113),Z3794,Z6436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z6480,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1464 u76 76) u84 84),Z2731,(R (R (R (R Z4774 u8 8) u36 36) u72 72) u100 100)⟩,⟨⟨Z555,Z6674,Z555,Z555⟩,Z1811,(R Z2887 u128 128),(R (R Z5212 u36 36) u100 100)⟩,⟨⟨(R u20 (R u4 Z1008 4) 20),Z7531,(R u20 (R u4 Z1008 4) 20),(R u20 (R u4 Z1008 4) 20)⟩,Z2189,(R u64 Z3063 64),Z5798⟩,⟨(R u29 Z1255 29),(R u64 Z2452 64),Z3464,Z6228⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6518,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u93 Z1496 93),Z2771,(R (R Z4823 u8 8) u72 72)⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z6915,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,Z1940,Z2947,(R (R Z5467 u36 36) u100 100)⟩,⟨⟨Z1122,Z7725,Z1122,Z1122⟩,(R u12 Z2249 12),Z3098,Z6058⟩,⟨Z1344,(R u49 Z2523 49),Z3635,Z6350⟩⟩,⟨⟨⟨Z340,Z6570,Z340,Z340⟩,(R u29 Z1556 29),(R u63 Z2796 63),(R (R Z4847 u8 8) u72 72)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z7024,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,(R (R u39 Z2001 39) u47 47),Z2988,(R (R Z5611 u36 36) u100 100)⟩,⟨Z1170,(R u109 Z2313 109),Z3209,Z6118⟩,⟨Z1388,Z2575,Z3735,Z6410⟩⟩,⟨⟨⟨(R u12 Z475 12),Z6620,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u80 Z1638 80),(R u64 Z2851 64),(R (R Z4872 u8 8) u72 72)⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z7312,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,(R u109 Z2122 109),Z3041,Z5744⟩,⟨Z1201,(R u45 Z2331 45),Z3317,Z6182⟩,⟨(R u12 Z1416 12),(R u113 Z2617 113),Z3813,Z6444⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z6494,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u93 Z1484 93),Z2743,(R (R Z4799 u8 8) u72 72)⟩,⟨⟨(R Z560 u76 76),Z6684,(R Z560 u76 76),(R Z560 u76 76)⟩,(R (R Z1815 u97 97) u100 100),(R Z2891 u128 128),(R (R Z5271 u36 36) u100 100)⟩,⟨⟨(R u93 Z1076 93),Z7542,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R Z2212 u47 47),(R u64 Z3069 64),Z5839⟩,⟨(R u93 Z1292 93),(R Z2482 u128 128),Z3505,Z6248⟩⟩,⟨⟨⟨(R u14 Z267 14),Z6534,(R u14 Z267 14),(R u14 Z267 14)⟩,(R u29 Z1502 29),Z2776,(R (R Z4829 u8 8) u72 72)⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z6953,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,Z1962,Z2969,Z5477⟩,⟨⟨Z1132,Z7835,Z1132,Z1132⟩,Z2269,(R Z3103 u128 128),Z6072⟩,⟨Z1349,(R u49 Z2528 49),Z3644,Z6368⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u103 103),Z6582,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,(R u29 Z1567 29),Z2820,(R (R Z4854 u8 8) u72 72)⟩,⟨⟨Z927,Z7180,Z927,Z927⟩,Z2044,Z2996,(R (R Z5666 u36 36) u100 100)⟩,⟨Z1179,(R u109 Z2317 109),(R u64 (R u63 Z3266 63) 64),Z6126⟩,⟨Z1393,(R u49 Z2587 49),Z3758,Z6420⟩⟩,⟨⟨⟨(R (R Z507 u76 76) u78 78),Z6634,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,(R Z1654 u128 128),(R u64 Z2857 64),(R (R Z4885 u8 8) u72 72)⟩,⟨⟨(R u20 Z994 20),Z7390,(R u20 Z994 20),(R u20 Z994 20)⟩,Z2151,(R Z3048 u127 127),(R (R Z5759 u36 36) u100 100)⟩,⟨(R u20 Z1212 20),(R u45 (R u14 Z2338 14) 45),Z3335,Z6190⟩,⟨(R u12 Z1425 12),Z2659,Z3843,Z6456⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16568 ok16568)
