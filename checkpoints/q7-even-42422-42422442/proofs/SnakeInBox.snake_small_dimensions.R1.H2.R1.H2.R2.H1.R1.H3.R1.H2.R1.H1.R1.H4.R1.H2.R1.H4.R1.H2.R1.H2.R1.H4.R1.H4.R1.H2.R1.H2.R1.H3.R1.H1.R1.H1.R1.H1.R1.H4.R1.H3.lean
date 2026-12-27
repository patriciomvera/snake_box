import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s29340 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 57349) (lf 57349)) (node (lf 11142112669538808283150) (lf 954875276826345488) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7449665551) (lf 9298113888429124780108) (lf 7449665551) (lf 7449665551)) (lf 139104396091597)) (node (node (lf 9740205152082650513412) (lf 13086752784) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 135801968418967) (lf 136351656640566) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748167) (lf 7674674273965792755724) (lf 119311441748167) (lf 119311441748167)) (lf 68727329169461)) (node (node (lf 14295670933) (lf 94568939520044) (lf 14295670933) (lf 14295670933)) (node (lf 17114325167) (lf 7896107275837910876200) (lf 17114325167) (lf 17114325167)) (node (lf 6510338135) (lf 127554489745446) (lf 6510338135) (lf 6510338135)) (lf 66528440393785)) (node (node (lf 100617059360903) (lf 1135039060579942512) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745161) (lf 1135006070465888308) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798631) (lf 8560181070686570725444) (lf 7986798631) (lf 7986798631)) (lf 3162383))) (node (node (node (lf 1335443) (lf 3260771) (lf 1335443) (lf 1335443)) (node (lf 3691421747) (lf 109962437656616) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395921) (lf 78074452492296) (lf 53331750395921) (lf 53331750395921)) (lf 69826572574767)) (node (node (lf 13624500363) (lf 12080930868) (lf 13624500363) (lf 13624500363)) (node (lf 66524816023605) (lf 131954818023496) (lf 66524816023605) (lf 66524816023605)) (node (lf 9076798002144061472918) (lf 7969822180245194080270) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 136905641205941)) (node (node (lf 1810573) (lf 1080962877555081268) (lf 1810573) (lf 1810573)) (node (lf 1613893) (lf 900814488306450476) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 118759604551736) (lf 942183) (lf 942183)) (lf 136905641238713)) (node (node (lf 31338833158153) (lf 16643981328) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595131529) (lf 1116992771199598646) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205487820872) (lf 8560262142076933308496) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3260711))) (node (node (node (lf 11074084997) (lf 3309941) (lf 11074084997) (lf 11074084997)) (node (lf 101716973740181) (lf 11543511084) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309215443) (lf 127552476479496) (lf 16309215443) (lf 16309215443)) (lf 1144046262788341934)) (node (node (lf 25839664226315) (lf 14228676692) (lf 25839664226315) (lf 25839664226315)) (node (lf 1414164371881738282) (lf 139652204838996) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 136903762043081) (lf 101165136543766) (lf 136903762043081) (lf 136903762043081)) (lf 66528440148023)) (node (node (lf 29140078370853) (lf 131952334995520) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 9371765740242601426990) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1597603) (lf 1622086) (lf 1597603) (lf 1597603)) (lf 139104597409980)) (node (node (lf 1400875) (lf 810743593928343568) (lf 1400875) (lf 1400875)) (node (lf 1053954476615417994) (lf 9372062982216054931510) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136905372803273) (lf 134155988795496) (lf 136905372803273) (lf 136905372803273)) (lf 3211577))) (node (node (node (lf 4764917767) (lf 3506557) (lf 4764917767) (lf 4764917767)) (node (lf 9002857884217955877012) (lf 139649654702126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311307415701) (lf 8560262102494514708488) (lf 119311307415701) (lf 119311307415701)) (lf 132507124990160)) (node (node (lf 10134659219) (lf 17046683715) (lf 10134659219) (lf 10134659219)) (node (lf 1548469) (lf 774711499179786280) (lf 1548469) (lf 1548469)) (node (lf 1728715) (lf 134151425392676) (lf 1728715) (lf 1728715)) (lf 140204310421719)) (node (node (lf 6641602578041397330052) (lf 1117004865827602499) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 48933166964805) (lf 9298113871936450363438) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241445) (lf 2015350) (lf 15638241445) (lf 15638241445)) (lf 3187075)) (node (node (lf 11068532865973856059404) (lf 1080963973643681808) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130306155323589) (lf 138546787385408) (lf 130306155323589) (lf 130306155323589)) (lf 68727060930667) (lf 3260741)))) (node (node (node (node (lf 1106053) (lf 3293529) (lf 1106053) (lf 1106053)) (node (lf 11142328850567594819598) (lf 1117009263874179088) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12322920488879407022094) (lf 1144026463994642508) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 139104127590573)) (node (node (lf 109960357789828) (lf 112163272884240) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653869361651925142) (lf 13690830912) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110881943) (lf 114358605185036) (lf 122610110881943) (lf 122610110881943)) (lf 112434528969722038816768052)) (node (node (lf 1252030384766599174) (lf 810743593928343587) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1441187619047702584) (lf 918826689403387944) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523604055) (lf 101166210285606) (lf 8523604055) (lf 8523604055)) (lf 66528306077753)) (node (node (lf 6715398561535624495238) (lf 11274616848) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 110514274869385) (lf 7896107282434980642868) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 8560262135479863541828) (lf 15638257863) (lf 15638257863)) (lf 3522833))) (node (node (node (lf 872488965) (lf 3309929) (lf 872488965) (lf 872488965)) (node (lf 12282388627) (lf 11275075624) (lf 12282388627) (lf 12282388627)) (node (lf 62127843385361) (lf 6789140484234552836104) (lf 62127843385361) (lf 62127843385361)) (lf 8523735087)) (node (node (lf 24740152582149) (lf 12214362166) (lf 24740152582149) (lf 24740152582149)) (node (lf 136901614297269) (lf 116561923440716) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526426882133) (lf 127552879132686) (lf 66526426882133) (lf 66526426882133)) (lf 139104664330421)) (node (node (lf 1826967) (lf 918834390481076278) (lf 1826967) (lf 1826967)) (node (lf 97926681079912863791333380) (lf 954857685445673004) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 135252279214136) (lf 1990885) (lf 1990885)) (lf 1121531563521933496)) (node (node (lf 10920940896786378440712) (lf 810740295393411088) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 128107668906121) (lf 9150485880549023481910) (lf 128107668906121) (lf 128107668906121)) (node (lf 136905372803303) (lf 118761215164496) (lf 136905372803303) (lf 136905372803303)) (lf 3391789))) (node (node (node (lf 13221601413) (lf 3375481) (lf 13221601413) (lf 13221601413)) (node (lf 134702322573461) (lf 139649520484396) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327403610181) (lf 7674674271766769500168) (lf 64327403610181) (lf 64327403610181)) (lf 62129856946257)) (node (node (lf 11745222791) (lf 786499) (lf 11745222791) (lf 11745222791)) (node (lf 1564851) (lf 138552827412566) (lf 1564851) (lf 1564851)) (node (lf 136354006221000) (lf 7969930271034297679894) (lf 136354006221000) (lf 136354006221000)) (lf 113039213253971786519461942)) (node (node (lf 88255274378863047984037892) (lf 963880277192015907) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5839069255) (lf 95663954591790) (lf 5839069255) (lf 5839069255)) (node (lf 7852597349) (lf 134154378182736) (lf 7852597349) (lf 7852597349)) (lf 2089087)) (node (node (lf 15772000427) (lf 1116988373152940048) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 1135017065582231616) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052579048063176) (lf 135256305746036) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3522875))) (node (node (node (lf 11208302727) (lf 3408255) (lf 11208302727) (lf 11208302727)) (node (lf 65424767508519) (lf 116560312827956) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834406084) (lf 134149546344456) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577896691)) (node (node (lf 14161207443) (lf 107213658521640) (lf 14161207443) (lf 14161207443)) (node (lf 2072765) (lf 7379508369780556333096) (lf 2072765) (lf 2072765)) (node (lf 6510321741) (lf 101166076067876) (lf 6510321741) (lf 6510321741)) (lf 140204310323383)) (node (node (lf 8412526040113556504708) (lf 1080980469741125716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453641) (lf 1135002771931267118) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547845) (lf 8560226100085774745656) (lf 16443547845) (lf 16443547845)) (lf 3416479)) (node (node (lf 130303739125901) (lf 109955995140112) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323533) (lf 1144050653250650176) (lf 130306155323533) (lf 130306155323533)) (lf 68726792429613) (lf 3211591)))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (node (lf 131403384938639) (lf 1117024657037197328) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436448785) (lf 1117009263874277460) (lf 5436448785) (lf 5436448785)) (lf 9298240007368016167084)) (node (node (lf 109962438189188) (lf 131952334995472) (lf 109962438189188) (lf 109962438189188)) (node (lf 1515577) (lf 16107044928) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 90169483231246) (lf 135804116164807) (lf 135804116164807)) (lf 136905641320629)) (node (node (lf 12282159239) (lf 954870335063883822) (lf 12282159239) (lf 12282159239)) (node (lf 565315) (lf 9298275998224501112872) (lf 565315) (lf 565315)) (node (lf 2089183) (lf 114360350015526) (lf 2089183) (lf 2089183)) (lf 13872496542763149099064)) (node (node (lf 8486322024707295297670) (lf 12214255632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906183) (lf 9298077846437966217268) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911015) (lf 129755526299716) (lf 16040911015) (lf 16040911015)) (lf 3277079))) (node (node (node (lf 1409392645) (lf 3375473) (lf 1409392645) (lf 1409392645)) (node (lf 1482805) (lf 139649252048936) (lf 1482805) (lf 1482805)) (node (lf 16107839692) (lf 6789149491433807593480) (lf 16107839692) (lf 16107839692)) (lf 132507192058031)) (node (node (lf 11610988683) (lf 1597504) (lf 11610988683) (lf 11610988683)) (node (lf 136351858475188) (lf 136353133035596) (lf 136351858475188) (lf 136351858475188)) (node (lf 53332287332425) (lf 101165002326036) (lf 53332287332425) (lf 53332287332425)) (lf 9298276040563618382004)) (node (node (lf 122058542596238) (lf 1135007172595253302) (lf 122058542596238) (lf 122058542596238)) (node (lf 125907840344261) (lf 1144008871808598060) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 127556503011396) (lf 1990887) (lf 1990887)) (lf 1121530463204868280)) (node (node (lf 101716168319113) (lf 92365419511824) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262138234951729288) (lf 9371864823832450269238) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835915945) (lf 130855843250256) (lf 136904835915945) (lf 136904835915945)) (lf 3359023))) (node (node (node (lf 7231862348606289805445) (lf 3539321) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 134702591025317) (lf 109962840309806) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762089264516544363790356) (lf 7305793433487435923464) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1657386792662138960)) (node (node (lf 44531361898505) (lf 16107724912) (lf 44531361898505) (lf 44531361898505)) (node (lf 1548349) (lf 16912449632) (lf 1548349) (lf 1548349)) (node (lf 761931) (lf 6789149506826970382372) (lf 761931) (lf 761931)) (lf 136905775538391)) (node (node (lf 95119098552453) (lf 1135017070347386952) (lf 95119098552453) (lf 95119098552453)) (node (lf 127008023044231) (lf 8855337970971087274030) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315693637) (lf 134154915053656) (lf 7315693637) (lf 7315693637)) (lf 1720444884026638398)) (node (node (lf 1417261) (lf 900818886352863248) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 1144026463994478656) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7449976939) (lf 3440961))) (node (node (node (lf 13355835527) (lf 1335312) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123407855638) (lf 138550545711156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 90169349013516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577880243)) (node (node (lf 1243022085866012676) (lf 107213658783784) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 8523358271) (lf 954855485616947240) (lf 8523358271) (lf 8523358271)) (node (lf 8389369933) (lf 118758262374436) (lf 8389369933) (lf 8389369933)) (lf 9372063017957968363702)) (node (node (lf 88859811120682653817520134) (lf 1135024764781297750) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852101) (lf 7379517383576880857140) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 114361557975096) (lf 1892455) (lf 1892455)) (lf 3547567)) (node (node (lf 1062952877763674276) (lf 136347495432208) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898132676) (lf 9371864833728054919240) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132507057873101) (lf 3490125)))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (node (lf 1071961176664260750) (lf 94569274638376) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223377) (lf 1080981565830070358) (lf 6510223377) (lf 6510223377)) (lf 9298240007367613317292)) (node (node (lf 11476770955) (lf 139651063988240) (lf 11476770955) (lf 11476770955)) (node (lf 35737953558569) (lf 112163608428616) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798002144061571270) (lf 101164599672846) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 139104933028069)) (node (node (lf 1220749) (lf 1135014320159031342) (lf 1220749) (lf 1220749)) (node (lf 1614019) (lf 9297969755648862617644) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348688) (lf 134151559610406) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 136905775456473)) (node (node (lf 57727112241189) (lf 14227767312) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035269) (lf 900819985864589366) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 8560262136579375169606) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260709))) (node (node (node (lf 4630683653) (lf 3539313) (lf 4630683653) (lf 4630683653)) (node (lf 93089501971846011145191444) (lf 11543248940) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839167571) (lf 107761266884616) (lf 5839167571) (lf 5839167571)) (lf 1144046262788374758)) (node (node (lf 112711552835717) (lf 13691543628) (lf 112711552835717) (lf 112711552835717)) (node (lf 499755) (lf 14227865684) (lf 499755) (lf 499755)) (node (lf 12691900407449987498068) (lf 101165002326036) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 2023543)) (node (node (lf 1368227) (lf 109964249595968) (lf 1368227) (lf 1368227)) (node (lf 125908377247941) (lf 810743594733699118) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925315) (lf 118760544075846) (lf 1925315) (lf 1925315)) (lf 1711436585662906428)) (node (node (lf 1044928033423917192) (lf 1144006672784883728) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 630859) (lf 1135007169977778230) (lf 630859) (lf 630859)) (node (lf 132506789388457) (lf 129756868477016) (lf 132506789388457) (lf 132506789388457)) (lf 3391797))) (node (node (node (lf 4764803079) (lf 3391869) (lf 4764803079) (lf 4764803079)) (node (lf 6936804533563976614036) (lf 11677728814) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307530389) (lf 7674737322161552801800) (lf 119311307530389) (lf 119311307530389)) (lf 132507192074449)) (node (node (lf 1225023080250851340) (lf 16912769148) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 4094074925) (lf 139654083887216) (lf 4094074925) (lf 4094074925)) (node (lf 1810643) (lf 107763145932836) (lf 1810643) (lf 1810643)) (lf 140204444672183)) (node (node (lf 125905424130181) (lf 963882481382768716) (lf 125905424130181) (lf 125905424130181)) (node (lf 8486466154191170060422) (lf 918829987938271278) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6778560549) (lf 134156257230956) (lf 6778560549) (lf 6778560549)) (lf 140204243140798)) (node (node (lf 59926403915789) (lf 1144013269854748688) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871749) (lf 1144030862041055296) (lf 130305886871749) (lf 130305886871749)) (lf 16040943819) (lf 3547567))) (node (node (node (lf 7305658333200028598407) (lf 107214463729680) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 105015777091735) (lf 112162400469046) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106488855) (lf 114358605185036) (lf 48934106488855) (lf 48934106488855)) (lf 68727329415221)) (node (node (lf 14295408787) (lf 94568939257900) (lf 14295408787) (lf 14295408787)) (node (lf 12819292335) (lf 1134999473396121640) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 101166210285606) (lf 16980353229) (lf 16980353229)) (lf 9372058511608756486326)) (node (node (lf 127005338443943) (lf 138551552344160) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166948361) (lf 918833285130879028) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274535) (lf 130854232637496) (lf 7047274535) (lf 7047274535)) (lf 3293449)) (node (node (lf 1062952877763625100) (lf 1080973869248479248) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854107422429315212) (lf 1117002666804510792) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 130307900154029) (lf 3457359))))) (node (node (node (node (node (lf 155653) (lf 3359063) (lf 155653) (lf 155653)) (node (lf 11142328850567594852390) (lf 1080976068271767568) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12322920488879407054918) (lf 1080976068271931468) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 139104396091565)) (node (node (lf 110512261111943) (lf 109964249595920) (lf 110512261111943) (lf 110512261111943)) (node (lf 135801968320663) (lf 138550679928886) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415315) (lf 7969822179145682452492) (lf 135804250415315) (lf 135804250415315)) (lf 112434676557187077582389332)) (node (node (lf 117110136283269) (lf 107213927219244) (lf 117110136283269) (lf 117110136283269)) (node (lf 2089151) (lf 9298059825442386935848) (lf 2089151) (lf 2089151)) (node (lf 794719) (lf 129753513033766) (lf 794719) (lf 794719)) (lf 66528440295513)) (node (node (lf 127005875364007) (lf 1144046257687216240) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614661) (lf 1144013269854847028) (lf 114912455614661) (lf 114912455614661)) (node (lf 6912794663) (lf 108864805060676) (lf 6912794663) (lf 6912794663)) (lf 3375377))) (node (node (node (lf 1597587) (lf 3342691) (lf 1597587) (lf 1597587)) (node (lf 12282405043) (lf 112161460944936) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418129) (lf 78074452492296) (lf 62127843418129) (lf 62127843418129)) (lf 7584210991)) (node (node (lf 909820592747806859) (lf 12080144436) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 66524816023593) (lf 136352864600136) (lf 66524816023593) (lf 66524816023593)) (node (lf 9076798001593970114710) (lf 101164599672846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905641074869)) (node (node (lf 120958896734348) (lf 1135006073083625524) (lf 120958896734348) (lf 120958896734348)) (node (lf 46734412161093) (lf 954857684640202796) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 127555697705016) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 136905641107641)) (node (node (lf 57728185999397) (lf 16912449552) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107668971721) (lf 1135007169977516086) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807751488355205487820840) (lf 8707836094666878156880) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3309863))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 134702591025331) (lf 131952938975276) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430134419) (lf 129751499767816) (lf 14430134419) (lf 14430134419)) (lf 1144045712696983726)) (node (node (lf 3154255887) (lf 14362001475) (lf 3154255887) (lf 3154255887)) (node (lf 1564861) (lf 14362083414) (lf 1564861) (lf 1564861)) (node (lf 136903762026697) (lf 118757322850326) (lf 136903762026697) (lf 136903762026697)) (lf 69826975260759)) (node (node (lf 24741763391493) (lf 131948912074816) (lf 24741763391493) (lf 24741763391493)) (node (lf 8412670170696942895236) (lf 900815587818078254) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 127557308317776) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 139104597278908)) (node (node (lf 3154485291) (lf 819750793317302288) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 918844280247222336) (lf 1679437) (lf 1679437)) (node (lf 136905372803241) (lf 135255500439656) (lf 136905372803241) (lf 136905372803241)) (lf 3359035))) (node (node (node (lf 4765048839) (lf 3539325) (lf 4765048839) (lf 4765048839)) (node (lf 9002857885867424645268) (lf 100067638165556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704738771093) (lf 118756383326216) (lf 134704738771093) (lf 134704738771093)) (lf 132507124957392)) (node (node (lf 12013707411) (lf 17047249022) (lf 12013707411) (lf 12013707411)) (node (lf 16980091061) (lf 7379472340983537303592) (lf 16980091061) (lf 16980091061)) (node (lf 122060556353738) (lf 135250937036836) (lf 122060556353738) (lf 122060556353738)) (lf 140204310421687)) (node (node (lf 8412526040113757855906) (lf 1135019269370642508) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259987013) (lf 963865984212058158) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 107764488110136) (lf 16443613413) (lf 16443613413)) (lf 3293443)) (node (node (lf 11068532865973856010252) (lf 1116992771199516688) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912724033677) (lf 139646433230912) (lf 114912724033677) (lf 114912724033677)) (lf 68727060930637) (lf 3293509)))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 96218744414351) (lf 1135023662652096528) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712209) (lf 9150666036628746534988) (lf 1712209) (lf 1712209)) (lf 130307497500845)) (node (node (lf 900812293645844612) (lf 116553870237712) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9076626847213796245654) (lf 14227767360) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415303) (lf 8707836057283482812428) (lf 135804250415303) (lf 135804250415303)) (lf 112434676557187076642734132)) (node (node (lf 1252047976952643590) (lf 819750800632234030) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 175926223028284) (lf 963862685677174824) (lf 175926223028284) (lf 175926223028284)) (node (lf 1040479) (lf 107763280150566) (lf 1040479) (lf 1040479)) (lf 66528305946681)) (node (node (lf 8486322024707362447522) (lf 11543085072) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 119311039013063) (lf 9150485879449511854132) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638257831) (lf 8707836088069808390212) (lf 15638257831) (lf 15638257831)) (lf 3195157))) (node (node (node (lf 1409359877) (lf 3342697) (lf 1409359877) (lf 1409359877)) (node (lf 16308953267) (lf 131952670539816) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192721) (lf 8560027915313891016712) (lf 62128917192721) (lf 62128917192721)) (lf 140203907735787)) (node (node (lf 42334217707533) (lf 13087719478) (lf 42334217707533) (lf 42334217707533)) (node (lf 136901614297257) (lf 117661435084876) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332287348809) (lf 134149948997646) (lf 53332287348809) (lf 53332287348809)) (lf 134705544077493)) (node (node (lf 1564815) (lf 918834384642531382) (lf 1564815) (lf 1564815)) (node (lf 97926681115941660810297348) (lf 1080958476085887020) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 1507384) (lf 1876163) (lf 1876163)) (lf 1121531563521802424)) (node (node (lf 128104447402149) (lf 819747494782369808) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443769540) (lf 9298059833138968330294) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789404873) (lf 9076843033735778336848) (lf 132506789404873) (lf 132506789404873)) (lf 3457325))) (node (node (node (lf 11074183301) (lf 3424633) (lf 11074183301) (lf 11074183301)) (node (lf 103916265447589) (lf 98967723868206) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972254741) (lf 7969822176946659196936) (lf 48933972254741) (lf 48933972254741)) (lf 62129722695761)) (node (node (lf 95667109314694) (lf 1597536) (lf 95667109314694) (lf 95667109314694)) (node (lf 1564843) (lf 139652339056726) (lf 1564843) (lf 1564843)) (node (lf 136354006204616) (lf 114359276273686) (lf 136354006204616) (lf 136354006204616)) (lf 113038991888536552793096246)) (node (node (lf 88255274414891845003001860) (lf 963880277192015939) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 1116988373153087534) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 1704016) (lf 7047258181) (lf 7047258181)) (lf 1720444884563640414)) (node (node (lf 11745452171) (lf 1135002771930857488) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 1144024264971190336) (lf 44535388872717) (lf 44535388872717)) (lf 9150666052579048063144) (lf 3350935))) (node (node (node (lf 13355786375) (lf 3473791) (lf 13355786375) (lf 13355786375)) (node (lf 65424767508503) (lf 12080382004) (lf 65424767508503) (lf 65424767508503)) (node (lf 8117540287063797563540) (lf 78074720927756) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16443662547)) (node (node (lf 14161436819) (lf 918826693899681832) (lf 14161436819) (lf 14161436819)) (node (lf 1564735) (lf 7379517376979811090472) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 107763145932836) (lf 8389402717) (lf 8389402717)) (lf 140204310192311)) (node (node (lf 30239724216359) (lf 1080980471888609364) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745223) (lf 1144009971320225838) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547813) (lf 8707800052675719594040) (lf 16443547813) (lf 16443547813)) (lf 3449251)) (node (node (lf 130304812884133) (lf 112155286831120) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629957) (lf 1144052852273938496) (lf 130306960629957) (lf 130306960629957)) (lf 68726792233005) (lf 3260743)))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 1138823) (lf 1138823)) (node (lf 855780147877691534) (lf 1135043453861691408) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510223433) (lf 1144030862041153620) (lf 6510223433) (lf 6510223433)) (lf 8855504637150434525356)) (node (node (lf 1138699) (lf 131954482479120) (lf 1138699) (lf 1138699)) (node (lf 35737953558581) (lf 16643981376) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 90169483231246) (lf 118211661586583) (lf 118211661586583)) (lf 139104664576213)) (node (node (lf 14429642887) (lf 95668451147822) (lf 14429642887) (lf 14429642887)) (node (lf 581699) (lf 9372062974519473537064) (lf 581699) (lf 581699)) (node (lf 12986944728738600517712) (lf 118758396592166) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 136905775554793)) (node (node (lf 1384489) (lf 524304) (lf 1384489) (lf 1384489)) (node (lf 119310502125705) (lf 9298122882434240004148) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781959) (lf 134153572876356) (lf 16577781959) (lf 16577781959)) (lf 3178789))) (node (node (node (lf 2483134469) (lf 3408241) (lf 2483134469) (lf 2483134469)) (node (lf 31339638464533) (lf 95669054717996) (lf 31339638464533) (lf 31339638464533)) (node (lf 16107839688) (lf 8560036922513145774088) (lf 16107839688) (lf 16107839688)) (lf 140203907735727)) (node (node (lf 13758472331) (lf 13423108168) (lf 13758472331) (lf 13758472331)) (node (lf 136351858475176) (lf 138552156323916) (lf 136351858475176) (lf 136351858475176)) (node (lf 66526963769429) (lf 129752305074196) (lf 66526963769429) (lf 66526963769429)) (lf 9150688575524852891828)) (node (node (lf 303139) (lf 1144014371850010678) (lf 303139) (lf 303139)) (node (lf 112713432342661) (lf 9150666019036560490540) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 129755526299716) (lf 1892547) (lf 1892547)) (lf 2072701)) (node (node (lf 128105521160329) (lf 1080956277062172688) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769480) (lf 9150539923744552026166) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108608430249) (lf 134154378182736) (lf 128108608430249) (lf 128108608430249)) (lf 3408175))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 134702591025301) (lf 112161863598126) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632852) (lf 7969876220142187741192) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1657386792527921232)) (node (node (lf 44531361882121) (lf 16644333688) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362575925) (lf 17046683744) (lf 4362575925) (lf 4362575925)) (node (lf 778315) (lf 8560036937906308562980) (lf 778315) (lf 778315)) (lf 136905775538359)) (node (node (lf 125905692598437) (lf 1144024269602144328) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575462789314) (lf 9298059828740921819182) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693605) (lf 135254426697816) (lf 7315693605) (lf 7315693605)) (lf 140204310388927)) (node (node (lf 24741897609229) (lf 954862082686615568) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 1080980466318344256) (lf 114912724082885) (lf 114912724082885)) (lf 16040960235) (lf 3473729))) (node (node (node (lf 11208417415) (lf 548880) (lf 11208417415) (lf 11208417415)) (node (lf 93696104703966975552176150) (lf 139650057355316) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834291348) (lf 91268860657676) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16309182643)) (node (node (lf 1243039680132456466) (lf 1144006675268616232) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 4228309039) (lf 92365419708456) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 129753378816036) (lf 14832804045) (lf 14832804045)) (lf 9372063017957968232630)) (node (node (lf 88859811120685952352403462) (lf 131954482479200) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874309) (lf 9150404814656219037748) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 118759604551736) (lf 7449944167) (lf 7449944167)) (lf 3383707)) (node (node (lf 1062944631225090188) (lf 138546787123216) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8117504253868195217548) (lf 954873078608461896) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507057873069) (lf 3539277)))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 1071961176664227982) (lf 98967321215016) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965201) (lf 1117024657037197408) (lf 7583965201) (lf 7583965201)) (lf 1957999)) (node (node (lf 13624254603) (lf 11275624488) (lf 13624254603) (lf 13624254603)) (node (lf 66524816023607) (lf 116561655005256) (lf 66524816023607) (lf 66524816023607)) (node (lf 8191327264458147414166) (lf 114358739402766) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 139104933028053)) (node (node (lf 1548437) (lf 1144009973803499566) (lf 1548437) (lf 1548437)) (node (lf 1630403) (lf 819749694476828716) (lf 1630403) (lf 1630403)) (node (lf 1585320401457315920) (lf 107764488110136) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 136905775456441)) (node (node (lf 31338833174537) (lf 14362001424) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455598217) (lf 918834384642506806) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 118760544075846) (lf 1908841) (lf 1908841)) (lf 3309861))) (node (node (node (lf 4630814725) (lf 3195253) (lf 4630814725) (lf 4630814725)) (node (lf 93091568025198314593337380) (lf 112161729380396) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150867) (lf 108860778528776) (lf 14430150867) (lf 14430150867)) (lf 9372026984762366017710)) (node (node (lf 13758734477) (lf 13690830915) (lf 13758734477) (lf 13758734477)) (node (lf 516147) (lf 131955623329876) (lf 516147) (lf 516147)) (node (lf 12691900407449987498056) (lf 107762072190996) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 69827109511283)) (node (node (lf 1400995) (lf 116561319460928) (lf 1400995) (lf 1400995)) (node (lf 117111747289221) (lf 9297969756748374245422) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925283) (lf 127556637229126) (lf 1925283) (lf 1925283)) (lf 1711436585126035516)) (node (node (lf 8560118005452542083208) (lf 94562295316496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15772262603) (lf 1144014369366736950) (lf 15772262603) (lf 15772262603)) (node (lf 136904835899593) (lf 130856380121176) (lf 136904835899593) (lf 136904835899593)) (lf 3424565))) (node (node (node (lf 1543626759) (lf 3416479) (lf 1543626759) (lf 1543626759)) (node (lf 9002857885867424759972) (lf 131953073193006) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117112149942421) (lf 108860778528776) (lf 117112149942421) (lf 117112149942421)) (lf 1085498367919587536)) (node (node (lf 1225023080250851336) (lf 16912449603) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 8389107765) (lf 138555109113976) (lf 8389107765) (lf 8389107765)) (node (lf 1810635) (lf 118758262374436) (lf 1810635) (lf 1810635)) (lf 136905775440087)) (node (node (lf 99517413499013) (lf 112156629106755) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575395639430) (lf 9371864819434403758126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906709733) (lf 1933420) (lf 15906709733) (lf 15906709733)) (lf 140203706269886)) (node (node (lf 11068316684945203691532) (lf 100059853537296) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 112713566560397) (lf 1117010363385823296) (lf 112713566560397) (lf 112713566560397)) (lf 16040943787) (lf 3178821))) (node (node (node (lf 1122313) (lf 100066497314832) (lf 1122313) (lf 1122313)) (node (lf 101717107859607) (lf 116560447045686) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003847) (lf 118756651761676) (lf 65426781003847) (lf 65426781003847)) (lf 68727597867093)) (node (node (lf 117110136283283) (lf 107213926957100) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564855) (lf 1144006672785080360) (lf 1564855) (lf 1564855)) (node (lf 1810637) (lf 107763280150566) (lf 1810637) (lf 1810637)) (lf 2039929)) (node (node (lf 100616656707719) (lf 139648916504672) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259970569) (lf 954862082686713908) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986864231) (lf 134152767569976) (lf 7986864231) (lf 7986864231)) (lf 3326217)) (node (node (lf 1433647) (lf 1117002666804314128) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 1144024264971386952) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104396091621) (lf 3490127))))) (node (node (node (node (node (lf 548871) (lf 3490135) (lf 548871) (lf 548871)) (node (lf 11142328842320922066958) (lf 1117004865827602448) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12322848423588385046542) (lf 1117004865827766348) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 132507057627309)) (node (node (lf 110512261111941) (lf 112161125400592) (lf 110512261111941) (lf 110512261111941)) (node (lf 7010591510958326464662) (lf 139650191573046) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748119) (lf 7969876222341210996748) (lf 119311441748119) (lf 119311441748119)) (lf 112434676557187077582389300)) (node (node (lf 954862087049461892) (lf 1080958479508570156) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1441187619047702584) (lf 9371846801737359360040) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523620447) (lf 1359910) (lf 8523620447) (lf 8523620447)) (lf 66528440295481)) (node (node (lf 127005338427527) (lf 1144050657881211000) (lf 127005338427527) (lf 127005338427527)) (node (lf 119310502125765) (lf 7527172400960118521908) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040927463) (lf 7969930296323065118788) (lf 16040927463) (lf 16040927463)) (lf 3457297))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148170899) (lf 116559507521576) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 6125057697579801018376) (lf 62128917192777) (lf 62128917192777)) (lf 8523735147)) (node (node (lf 1155085) (lf 13087703092) (lf 1155085) (lf 1155085)) (node (lf 11511308765289750364200) (lf 138551887888456) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1777753) (lf 114358739402766) (lf 1777753) (lf 1777753)) (lf 139104664461525)) (node (node (lf 1237135) (lf 1135014320561684532) (lf 1237135) (lf 1237135)) (node (lf 97926681115943860034904130) (lf 94564442964012) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892581) (lf 129754720993336) (lf 1892581) (lf 1892581)) (lf 136904835801273)) (node (node (lf 57727112224777) (lf 17046683664) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311039013001) (lf 1144014369366474806) (lf 119311039013001) (lf 119311039013001)) (node (lf 108807456308923179341512744) (lf 9002983999846767853648) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3326247))) (node (node (node (lf 10000375941) (lf 3277175) (lf 10000375941) (lf 10000375941)) (node (lf 99517816152213) (lf 136350985551916) (lf 99517816152213) (lf 99517816152213)) (node (lf 8929188018558074372242) (lf 134149546344456) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1974385)) (node (node (lf 9961448974183116652550) (lf 14362894422) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1548467) (lf 131955757547606) (lf 1548467) (lf 1548467)) (node (lf 119311374647496) (lf 1228822) (lf 119311374647496) (lf 119311374647496)) (lf 69826975260727)) (node (node (lf 88253503491431971867082756) (lf 139648916504640) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172895966150788) (lf 918829986595995694) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 129756331606096) (lf 1876069) (lf 1876069)) (lf 139104060407996)) (node (node (lf 11745468587) (lf 95661806960656) (lf 11745468587) (lf 11745468587)) (node (lf 59928551710789) (lf 954873077803057216) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789159081) (lf 134156257230956) (lf 132506789159081) (lf 132506789159081)) (lf 3391803))) (node (node (node (lf 9597689991) (lf 3359103) (lf 9597689991) (lf 9597689991)) (node (lf 1499191) (lf 12080119860) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 127552476479496) (lf 121510330671253) (lf 121510330671253)) (lf 132506990739664)) (node (node (lf 14161191059) (lf 774711505823563816) (lf 14161191059) (lf 14161191059)) (node (lf 1548461) (lf 783718698434543656) (lf 1548461) (lf 1548461)) (node (lf 1810525) (lf 1343524) (lf 1810525) (lf 1810525)) (lf 135805995245751)) (node (node (lf 8412490009117514285188) (lf 116554675683395) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 40136939708425) (lf 1080959575597514798) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 108863999754296) (lf 15906676933) (lf 15906676933)) (lf 3318163)) (node (node (lf 95119232770189) (lf 1135007169977434128) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960662733) (lf 1135039055815114816) (lf 130306960662733) (lf 130306960662733)) (lf 68727060930605) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 131403384971431) (lf 1144030862041055248) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510223437) (lf 9372026965513663807564) (lf 6510223437) (lf 6510223437)) (lf 139104127393965)) (node (node (lf 900812293645844612) (lf 116561319460880) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9076653869361651826838) (lf 14362001472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441649815) (lf 118756651761676) (lf 119311441649815) (lf 119311441649815)) (lf 139104933028083)) (node (node (lf 12282159251) (lf 95668450885678) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028280) (lf 1080956277062631464) (lf 175926223028280) (lf 175926223028280)) (node (lf 17114587351) (lf 108862791794726) (lf 17114587351) (lf 17114587351)) (lf 66527500640313)) (node (node (lf 8486285992611741450374) (lf 11677319184) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107132035271) (lf 9298059832039456702516) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577847527) (lf 118760409858116) (lf 16577847527) (lf 16577847527)) (lf 3277077))) (node (node (node (lf 2483101701) (lf 3244397) (lf 2483101701) (lf 2483101701)) (node (lf 16308920467) (lf 136350717116456) (lf 16308920467) (lf 16308920467)) (node (lf 132505178579145) (lf 90169080578056) (lf 132505178579145) (lf 132505178579145)) (lf 132507192090799)) (node (node (lf 9887652990688889487364) (lf 1335360) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 136901614280873) (lf 13690994764) (lf 136901614280873) (lf 136901614280873)) (node (lf 66526963769431) (lf 90169885884436) (lf 66526963769431) (lf 66526963769431)) (lf 9298276040563618513108)) (node (node (lf 1826959) (lf 100066497658934) (lf 1826959) (lf 1826959)) (node (lf 97926681115943859833552900) (lf 1116987273641721900) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 108864805060676) (lf 1876131) (lf 1876131)) (lf 9187586568371679461560)) (node (node (lf 101716168335497) (lf 92363272028176) (lf 101716168335497) (lf 101716168335497)) (node (lf 7969930299079227113608) (lf 918834385984782390) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789404841) (lf 127557308317776) (lf 132506789404841) (lf 132506789404841)) (lf 3506477))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (node (lf 103916265447573) (lf 100067235512366) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327403610133) (lf 8560117987306438590472) (lf 64327403610133) (lf 64327403610133)) (lf 13577312605488510992464)) (node (node (lf 9346855575561) (lf 16107462768) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466539) (lf 16107044960) (lf 1466539) (lf 1466539)) (node (lf 778333) (lf 118757322850326) (lf 778333) (lf 778333)) (lf 113039213253971785714155574)) (node (node (lf 88255274414894044026257412) (lf 1080973869248479299) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023060679) (lf 1135002771931004974) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258149) (lf 127557845188696) (lf 7047258149) (lf 7047258149)) (lf 1720444884563640382)) (node (node (lf 15772016811) (lf 819754091852234768) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162573) (lf 112156629106752) (lf 59928820162573) (lf 59928820162573)) (lf 8855486620552901755048) (lf 3375425))) (node (node (node (lf 10134610055) (lf 3506559) (lf 10134610055) (lf 10134610055)) (node (lf 65424633159703) (lf 131953475846196) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002018649834406036) (lf 81373255860236) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16443662515)) (node (node (lf 945853788350218387) (lf 963862690173468712) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4362592311) (lf 819747497601056808) (lf 4362592311) (lf 4362592311)) (node (lf 6241820749) (lf 108862657576996) (lf 6241820749) (lf 6241820749)) (lf 135805189939383)) (node (node (lf 88859811120685952419553314) (lf 1135023667417153620) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 48933166964745) (lf 9150666020136072118318) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369543845) (lf 8781587028970692018232) (lf 15369543845) (lf 15369543845)) (lf 3482023)) (node (node (lf 130303739076749) (lf 116553870213136) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 918844281589432392) (lf 121509793800333) (lf 121509793800333)) (lf 110016382146554406048989228) (lf 3391821)))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 1204359) (lf 1204359)) (node (lf 1071961176664260774) (lf 1144050653250650128) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5436416017) (lf 9150666041026793046100) (lf 5436416017) (lf 5436416017)) (lf 9298240007368015970476)) (node (node (lf 1006739467) (lf 138551552344080) (lf 1006739467) (lf 1006739467)) (node (lf 31339772813353) (lf 16912449600) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116164759) (lf 91268994875406) (lf 135804116164759) (lf 135804116164759)) (lf 139104664576181)) (node (node (lf 14429905047) (lf 107214061436974) (lf 14429905047) (lf 14429905047)) (node (lf 614467) (lf 783720899605282860) (lf 614467) (lf 614467)) (node (lf 12986944728738600517712) (lf 127554489745446) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 136905775554777)) (node (node (lf 31338833174565) (lf 13422362640) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147913) (lf 1080962874132398132) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 7969930297422576746566) (lf 16577781927) (lf 16577781927)) (lf 3195173))) (node (node (node (lf 4630618117) (lf 3457393) (lf 4630618117) (lf 4630618117)) (node (lf 64325255864357) (lf 98967589650476) (lf 64325255864357) (lf 64325255864357)) (node (lf 131955422757064) (lf 91268592222216) (lf 131955422757064) (lf 131955422757064)) (lf 140203773485231)) (node (node (lf 11610988677) (lf 13422362691) (lf 11610988677) (lf 11610988677)) (node (lf 136351858458792) (lf 139651667968076) (lf 136351858458792) (lf 136351858458792)) (node (lf 66526426865737) (lf 1212436) (lf 66526426865737) (lf 66526426865737)) (lf 9298262528114529304756)) (node (node (lf 319523) (lf 109955995140131) (lf 319523) (lf 319523)) (node (lf 125908377215173) (lf 9372062976718496792620) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 1605700) (lf 1892515) (lf 1892515)) (lf 1711436585663037532)) (node (node (lf 828755251310133384) (lf 1116985074618007568) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8560262142083443753096) (lf 1080963973644025910) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803301) (lf 135253889826896) (lf 136905372803301) (lf 136905372803301)) (lf 3457327))) (node (node (node (lf 1543577607) (lf 3219847) (lf 1543577607) (lf 1543577607)) (node (lf 134702859460773) (lf 116559910174766) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311307530437) (lf 8560172030501967134728) (lf 119311307530437) (lf 119311307530437)) (lf 132507192107241)) (node (node (lf 1224988445433233416) (lf 16643981379) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4362575917) (lf 136355548954736) (lf 4362575917) (lf 4362575917)) (node (lf 1558297154291384394) (lf 91270471270436) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 140204444672231)) (node (node (lf 99517145063557) (lf 954875276826345539) (lf 99517145063557) (lf 99517145063557)) (node (lf 963880284776317062) (lf 9371846805035894243374) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564549) (lf 1769560) (lf 7852564549) (lf 7852564549)) (lf 140204243271902)) (node (node (lf 59926403964965) (lf 1116991671687872528) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323595) (lf 1117009263874179136) (lf 130306155323595) (lf 130306155323595)) (lf 15906726091) (lf 3506497))) (node (node (node (lf 13355901063) (lf 1597456) (lf 13355901063) (lf 13355901063)) (node (lf 93696104730989123407757334) (lf 12214337590) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 101164465455116) (lf 1761367) (lf 1761367)) (lf 1108019665060905138)) (node (node (lf 1243039680132456452) (lf 783720904101576748) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 8523341879) (lf 1080956277062369320) (lf 8523341879) (lf 8523341879)) (node (lf 16980353237) (lf 130852890460196) (lf 16980353237) (lf 16980353237)) (lf 9150697582724241866934)) (node (node (lf 100617059377319) (lf 136347495694403) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120437257) (lf 9297978767246163886132) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986815079) (lf 127555697705016) (lf 7986815079) (lf 7986815079)) (lf 3178761)) (node (node (lf 1062952877763674252) (lf 139646432968720) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707800064226900869260) (lf 8855392028460266979400) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139104127639757) (lf 3359055)))) (node (node (node (node (lf 1335435) (lf 3539297) (lf 1335435) (lf 1335435)) (node (lf 8781505959233624260750) (lf 100066832859176) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395977) (lf 1135039055815114848) (lf 53331750395977) (lf 53331750395977)) (lf 69826572574823)) (node (node (lf 11476787339) (lf 11544059948) (lf 11476787339) (lf 11476787339)) (node (lf 66524279136297) (lf 117661166649416) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798002144061571222) (lf 1163278) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 139104933028021)) (node (node (lf 1810581) (lf 918833285130903604) (lf 1810581) (lf 1810581)) (node (lf 1663171) (lf 7379517379178834346028) (lf 1663171) (lf 1663171)) (node (lf 1585320401323098192) (lf 108863999754296) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 136905775325369)) (node (node (lf 57728185999399) (lf 786448) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906181) (lf 954863182198341686) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642281) (lf 129755660517446) (lf 66528037642281) (lf 66528037642281)) (lf 3326245))) (node (node (node (lf 9463472261) (lf 3228021) (lf 9463472261) (lf 9463472261)) (node (lf 93091568025198314593337364) (lf 116559775957036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309199059) (lf 114358336749576) (lf 16309199059) (lf 16309199059)) (lf 1080995317913796782)) (node (node (lf 918828891447050372) (lf 13691805772) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 516139) (lf 136353669906516) (lf 516139) (lf 516139)) (node (lf 119311441764553) (lf 114359142055956) (lf 119311441764553) (lf 119311441764553)) (lf 69827109511255)) (node (node (lf 1466531) (lf 10939531328) (lf 1466531) (lf 1466531)) (node (lf 8412670172896167502018) (lf 819750793988456494) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 129755660517446) (lf 1990851) (lf 1990851)) (lf 14020088509751603462204)) (node (node (lf 1044936279962468488) (lf 918828887084204048) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13758980235) (lf 9150666024534118629430) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899561) (lf 134154915053656) (lf 136904835899561) (lf 136904835899561)) (lf 3359031))) (node (node (node (lf 4764852231) (lf 3441021) (lf 4764852231) (lf 4764852231)) (node (lf 9002857885867424759956) (lf 136351119769646) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007239381) (lf 7969930263337716285448) (lf 134705007239381) (lf 134705007239381)) (lf 132507124990184)) (node (node (lf 1225023080250834952) (lf 16913031292) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 8389107757) (lf 139654620758136) (lf 8389107757) (lf 8389107757)) (node (lf 1827027) (lf 127554355527716) (lf 1827027) (lf 1827027)) (lf 136905775440055)) (node (node (lf 125906229502117) (lf 112163273048140) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 954858784957300782) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 1949806) (lf 16443580645) (lf 16443580645)) (lf 1148553160883421374)) (node (node (lf 11068532865973856059428) (lf 918834384642424848) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130305886871693) (lf 131948912312384) (lf 130305886871693) (lf 130305886871693)) (lf 1071986469458493610) (lf 3195205))) (node (node (node (lf 40134926016521) (lf 10939269136) (lf 40134926016521) (lf 40134926016521)) (node (lf 135802102669479) (lf 12214599734) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 134149814779916) (lf 65426780905495) (lf 65426780905495)) (lf 68727597867061)) (node (node (lf 12147925125) (lf 954857684640227372) (lf 12147925125) (lf 12147925125)) (node (lf 17114325175) (lf 7527172394363048755240) (lf 17114325175) (lf 17114325175)) (node (lf 2072797) (lf 114360350015526) (lf 2072797) (lf 2072797)) (lf 66528440393833)) (node (node (lf 127005875314855) (lf 139651063988320) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933703852041) (lf 98962489475124) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927719) (lf 135252279214136) (lf 7449927719) (lf 7449927719)) (lf 3178765)) (node (node (lf 61026049810471) (lf 1135017065582231568) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436399631) (lf 9372026963314640552008) (lf 5436399631) (lf 5436399631)) (lf 132507057823949) (lf 3539279))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328850567594852366) (lf 1135019264605519888) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12322920488879407054862) (lf 1135019264605683788) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 139104127590605)) (node (node (lf 92368171745412) (lf 112155286855696) (lf 92368171745412) (lf 92368171745412)) (node (lf 9076653869361651925158) (lf 13422362688) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610110881991) (lf 7969930265536739541004) (lf 122610110881991) (lf 122610110881991)) (lf 112434676557187077582258228)) (node (node (lf 1237015) (lf 1144008874291871788) (lf 1237015) (lf 1237015)) (node (lf 1441187619047702584) (lf 7822338313941447966760) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778327) (lf 8560118003799113007142) (lf 778327) (lf 778327)) (lf 66528440164409)) (node (node (lf 127005875298439) (lf 1144052854756982908) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595147973) (lf 7822320306140008218676) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 114362363281476) (lf 16577798375) (lf 16577798375)) (lf 3490065))) (node (node (node (lf 1089541) (lf 3211625) (lf 1089541) (lf 1089541)) (node (lf 16308936883) (lf 117659019165736) (lf 16308936883) (lf 16308936883)) (node (lf 53331750363153) (lf 90169080578056) (lf 53331750363153) (lf 53331750363153)) (lf 8523735143)) (node (node (lf 24740152582155) (lf 12215148598) (lf 24740152582155) (lf 24740152582155)) (node (lf 101717107974313) (lf 139651399532616) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332287348821) (lf 118756785979406) (lf 53332287348821) (lf 53332287348821)) (lf 139104664461493)) (node (node (lf 1564823) (lf 107214598045750) (lf 1564823) (lf 1564823)) (node (lf 97926090784102505085681668) (lf 918828888426643500) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925349) (lf 130854232637496) (lf 1925349) (lf 1925349)) (lf 1121531563521933528)) (node (node (lf 57728185999369) (lf 783718697226534928) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035209) (lf 8855337975369133785142) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751456828358694338600) (lf 9076770976141740277840) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3457321))) (node (node (node (lf 11074117765) (lf 3342711) (lf 11074117765) (lf 11074117765)) (node (lf 134702322573477) (lf 138550008840236) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 1114120) (lf 1744981) (lf 1744981)) (lf 62129856946281)) (node (node (lf 11745222795) (lf 1335392) (lf 11745222795) (lf 11745222795)) (node (lf 1548459) (lf 136353804124246) (lf 1548459) (lf 1548459)) (node (lf 136354006221012) (lf 107762206408726) (lf 136354006221012) (lf 136354006221012)) (lf 69826975031351)) (node (node (lf 88255274414894044227608610) (lf 918844280247222339) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1630279) (lf 954858784151830574) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 130855843250256) (lf 7315726437) (lf 7315726437)) (lf 1139544861982818492)) (node (node (lf 11611234443) (lf 954858784151683088) (lf 11611234443) (lf 11611234443)) (node (lf 42336231399437) (lf 1117002666804314176) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835670185) (lf 134156391448686) (lf 136904835670185) (lf 136904835670185)) (lf 3473723))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (node (lf 31339772698647) (lf 112162266251316) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470204565) (lf 129751499767816) (lf 134704470204565) (lf 134704470204565)) (lf 7986913395)) (node (node (lf 12013723795) (lf 92369916002344) (lf 12013723795) (lf 12013723795)) (node (lf 16980091053) (lf 783718700582027304) (lf 16980091053) (lf 16980091053)) (node (lf 6510321749) (lf 8560118002699601379364) (lf 6510321749) (lf 6510321749)) (lf 140204310323415)) (node (node (lf 8412526037914533249156) (lf 116561319559252) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933703852103) (lf 1116988373153349678) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676901) (lf 7969930289725995352120) (lf 15906676901) (lf 15906676901)) (lf 3350935)) (node (node (lf 130303739125925) (lf 1144014369366392848) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510062301325) (lf 1135043453861691456) (lf 121510062301325) (lf 121510062301325)) (lf 62129722466349) (lf 3162439)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 131403384971407) (lf 138546787385360) (lf 131403384971407) (lf 131403384971407)) (node (lf 7583965261) (lf 1080980466318442580) (lf 7583965261) (lf 7583965261)) (lf 9298240007368016167116)) (node (node (lf 109962438189190) (lf 10939531280) (lf 109962438189190) (lf 109962438189190)) (node (lf 9076653868811560468630) (lf 786496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415255) (lf 129751768203276) (lf 135804250415255) (lf 135804250415255)) (lf 136905641320661)) (node (node (lf 14429642899) (lf 954858789453594670) (lf 14429642899) (lf 14429642899)) (node (lf 175926223011896) (lf 1116985074618466344) (lf 175926223011896) (lf 175926223011896)) (node (lf 1827031) (lf 7969930279830390702118) (lf 1827031) (lf 1827031)) (lf 13872496543863466033208)) (node (node (lf 8486322021408760414342) (lf 12080021520) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912455614601) (lf 9371846808334429126708) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 127556503011396) (lf 16040911047) (lf 16040911047)) (lf 3211543))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 8929043885775664726162) (lf 138549740404776) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027423944) (lf 91268592222216) (lf 14027423944) (lf 14027423944)) (lf 140203907735783)) (node (node (lf 9887797121270329483274) (lf 548928) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 101717040857256) (lf 131955086458956) (lf 101717040857256) (lf 101717040857256)) (node (lf 66526426882121) (lf 90169885884436) (lf 66526426882121) (lf 66526426882121)) (lf 9298276040563618513076)) (node (node (lf 14966513807) (lf 107214598307894) (lf 14966513807) (lf 14966513807)) (node (lf 117111747322053) (lf 1135001672419639340) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 114362363281476) (lf 1925351) (lf 1925351)) (lf 1121531562716496056)) (node (node (lf 128104447402121) (lf 900812289282998288) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560226109437932765320) (lf 9150503894947532996662) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835915977) (lf 129756331606096) (lf 136904835915977) (lf 136904835915977)) (lf 3522861))) (node (node (node (lf 13221798021) (lf 3506553) (lf 13221798021) (lf 13221798021)) (node (lf 101716973625493) (lf 11677466670) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632900) (lf 101164197019656) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1657386792662171728)) (node (node (lf 44531361898509) (lf 16107044931) (lf 44531361898509) (lf 44531361898509)) (node (lf 104466222563498) (lf 16643981408) (lf 104466222563498) (lf 104466222563498)) (node (lf 761939) (lf 91270471270436) (lf 761939) (lf 761939)) (lf 140204444672243)) (node (node (lf 99517413531813) (lf 1080973874818842696) (lf 99517413531813) (lf 99517413531813)) (node (lf 118210990497927) (lf 1144009971319963694) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852630117) (lf 129756868477016) (lf 7852630117) (lf 7852630117)) (lf 1720444884563509310)) (node (node (lf 8633859947400709554314) (lf 98960341893136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 1117004865827602496) (lf 59928551661581) (lf 59928551661581)) (lf 9150634525732254580904) (lf 3408193))) (node (node (node (lf 11208351879) (lf 3539327) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730989123407855654) (lf 136351522422836) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9002984002601856041108) (lf 90169349013516) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577880275)) (node (node (lf 1220629) (lf 92369916264488) (lf 1220629) (lf 1220629)) (node (lf 4362592303) (lf 900812289283194920) (lf 4362592303) (lf 4362592303)) (node (lf 8389369941) (lf 114360215797796) (lf 8389369941) (lf 8389369941)) (lf 9372063017957968363734)) (node (node (lf 88859811084653856798556166) (lf 1080981569252753494) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259986953) (lf 819754092523339828) (lf 57729259986953) (lf 57729259986953)) (node (lf 9003074085041038983332) (lf 9076734934150581715000) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3514795)) (node (node (lf 846771849111306380) (lf 131948912050192) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886822541) (lf 8855355999663247949896) (lf 130305886822541) (lf 130305886822541)) (lf 139104396091627) (lf 3457357)))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 1335431) (lf 1335431)) (node (lf 1071952929991475342) (lf 1144052852273938448) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7584096337) (lf 9372062998708729348180) (lf 7584096337) (lf 7584096337)) (lf 9298226494919463764140)) (node (node (lf 9597722763) (lf 139648916504592) (lf 9597722763) (lf 9597722763)) (node (lf 66524279136309) (lf 17046683712) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116066455) (lf 91268994875406) (lf 135804116066455) (lf 135804116066455)) (lf 134706483601589)) (node (node (lf 963870385950048390) (lf 1080959579020197934) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 680003) (lf 7379508371979579588652) (lf 680003) (lf 680003)) (node (lf 1585320401457348696) (lf 129753513033766) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 136905775554745)) (node (node (lf 22542605918217) (lf 13690830864) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311039013061) (lf 1135006070466150452) (lf 119311039013061) (lf 119311039013061)) (node (lf 15503777959) (lf 114362497499206) (lf 15503777959) (lf 15503777959)) (lf 3227941))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (node (lf 64324987297813) (lf 100067101294636) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 101164197019656) (lf 1728595) (lf 1728595)) (lf 140203773452463)) (node (node (lf 13758472325) (lf 13423370312) (lf 13758472325) (lf 13758472325)) (node (lf 516157) (lf 117661971955796) (lf 516157) (lf 516157)) (node (lf 66526963769417) (lf 7674674278363839266836) (lf 66526963769417) (lf 66526963769417)) (lf 9298276040562678857908)) (node (node (lf 1351843) (lf 109955995164736) (lf 1351843) (lf 1351843)) (node (lf 117111478853765) (lf 6715425586424339398702) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 114362497499206) (lf 1990891) (lf 1990891)) (lf 1711436585663037500)) (node (node (lf 1044936279962468516) (lf 1134999473395925008) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1663051) (lf 1116992771199860790) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 127557845188696) (lf 132506789388489) (lf 132506789388489)) (lf 3522863))) (node (node (node (lf 2617319431) (lf 3375485) (lf 2617319431) (lf 2617319431)) (node (lf 134702322458773) (lf 117659421818926) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771155) (lf 107761266884616) (lf 134704738771155) (lf 134704738771155)) (lf 132507192107217)) (node (node (lf 10035389073414974177288) (lf 16644595832) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8389140541) (lf 138554572243056) (lf 8389140541) (lf 8389140541)) (node (lf 1827037) (lf 101166076067876) (lf 1827037) (lf 1827037)) (lf 140204444672215)) (node (node (lf 125906229469349) (lf 954875284275494988) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035937878814244998) (lf 7822338317239982850094) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564517) (lf 1900648) (lf 7852564517) (lf 7852564517)) (lf 140204243271870)) (node (node (lf 59926403964941) (lf 1135006070465789968) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724082829) (lf 1135023662652096576) (lf 114912724082829) (lf 114912724082829)) (lf 15906726059) (lf 3522881))) (node (node (node (lf 13356032135) (lf 98966985670672) (lf 13356032135) (lf 13356032135)) (node (lf 135802102669491) (lf 109963377180726) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426915254343) (lf 107761535320076) (lf 65426915254343) (lf 65426915254343)) (lf 2007157)) (node (node (lf 12147925139) (lf 819749701120606252) (lf 12147925139) (lf 12147925139)) (node (lf 8523341871) (lf 1116985074618204200) (lf 8523341871) (lf 8523341871)) (node (lf 1810645) (lf 134151425392676) (lf 1810645) (lf 1810645)) (lf 9372063017957162926262)) (node (node (lf 96218610196615) (lf 136352529055840) (lf 96218610196615) (lf 96218610196615)) (node (lf 57730333745221) (lf 900818886352961588) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274567) (lf 129754720993336) (lf 7047274567) (lf 7047274567)) (lf 3211529)) (node (node (lf 8707709974640019669132) (lf 918844280247222288) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 1080973869248675912) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104127639725) (lf 3440975)))) (node (node (node (node (lf 1597579) (lf 3162467) (lf 1597579) (lf 1597579)) (node (lf 1466419) (lf 11274813480) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 76974940848136) (lf 62128917192781) (lf 62128917192781)) (lf 8523751535)) (node (node (lf 13624270987) (lf 13087637548) (lf 13624270987) (lf 13624270987)) (node (lf 35737953542185) (lf 13422559304) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076770979996205891734) (lf 7674674275065304383502) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136905641205973)) (node (node (lf 1548429) (lf 963869287243235380) (lf 1548429) (lf 1548429)) (node (lf 1728707) (lf 819749696624312364) (lf 1728707) (lf 1728707)) (node (lf 942181) (lf 114361557975096) (lf 942181) (lf 942181)) (lf 136905641238745)) (node (node (lf 57727112241161) (lf 16107044880) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502109321) (lf 100062001102902) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129453998121) (lf 134153707094086) (lf 62129453998121) (lf 62129453998121)) (lf 3162407))) (node (node (node (lf 10000343173) (lf 3277173) (lf 10000343173) (lf 10000343173)) (node (lf 101716973740197) (lf 117659287601196) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916691) (lf 118756383326216) (lf 14295916691) (lf 14295916691)) (lf 1144046262788374702)) (node (node (lf 1171471) (lf 14227767363) (lf 1171471) (lf 1171471)) (node (lf 417835) (lf 138552693194836) (lf 417835) (lf 417835)) (node (lf 136903762043093) (lf 90170020102166) (lf 136903762043093) (lf 136903762043093)) (lf 69827109511223)) (node (node (lf 1351717) (lf 13087014976) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 819750796135940142) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 134153707094086) (lf 1990819) (lf 1990819)) (lf 139104597410012)) (node (node (lf 1044936279962452104) (lf 1135001672419213328) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15772246155) (lf 9298276005921082507318) (lf 15772246155) (lf 15772246155)) (node (lf 128108474212521) (lf 135254426697816) (lf 128108474212521) (lf 128108474212521)) (lf 3424567))) (node (node (node (lf 2617434119) (lf 3473789) (lf 2617434119) (lf 2617434119)) (node (lf 9002839869819446395028) (lf 138550143057966) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510599237781) (lf 114358336749576) (lf 121510599237781) (lf 121510599237781)) (lf 1085498367919587536)) (node (node (lf 1543675923) (lf 17046986878) (lf 1543675923) (lf 1543675923)) (node (lf 12685058221) (lf 139654889193596) (lf 12685058221) (lf 12685058221)) (node (lf 1827019) (lf 129753378816036) (lf 1827019) (lf 1827019)) (lf 136905775308983)) (node (node (lf 125906229436549) (lf 1080976073842098252) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453701) (lf 8855392014166615818286) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241477) (lf 1998964) (lf 15638241477) (lf 15638241477)) (lf 3162371)) (node (node (lf 11068532857727317475340) (lf 954863182198259728) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121510062301381) (lf 136347495694400) (lf 121510062301381) (lf 121510062301381)) (lf 1941613) (lf 3227973))) (node (node (node (lf 79791760605864921497911300) (lf 4496818192) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 135802102669463) (lf 131953610063926) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151174) (lf 1146892) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 66528305913909)) (node (node (lf 14295408773) (lf 963864889196724268) (lf 14295408773) (lf 14295408773)) (node (lf 1564847) (lf 7822320299542938452008) (lf 1564847) (lf 1564847)) (node (lf 1826911) (lf 118758396592166) (lf 1826911) (lf 1826911)) (lf 66528440393817)) (node (node (lf 127004935774343) (lf 1135039058432458864) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729796874249) (lf 1116991671687970868) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798663) (lf 7969885260326791331908) (lf 7986798663) (lf 7986798663)) (lf 3244301)) (node (node (lf 61026049777679) (lf 1144024264971190288) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449698375) (lf 954875277631717452) (lf 7449698375) (lf 7449698375)) (lf 132507057823917) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p29340 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11b22c0c19b00ae160438087e290a71414735478190a61e02778c03f01191f0e43387c305813bbe29b863c9d5700fc0444e1f8272387a3f1ceab0cce1b2c3f187a49ddb118c2654473807e021a237c46f09b211ca775c6df093d0d0e18c83429dd3138426f84989dcf00f40434ed787423b5a772c27f022d3b8e13381709db70c640248eda9dc309fc1594edf856a0acc17d8241849a09041674eab826a3aaa76ec5d10bd93b6e1f783409db31b3c2a147e38f96211a0c7c139031d1a0e34187658eca1f8a76bc55f0b9d3aae2c08eaa9dab09f40c74ed38ba618f2767c6550b0a18f2751cecf0c1d1f760e682ce8d9b3a8c3ee46c98d9a14843644ed1826a160c0b8457f862615fc23b834a8913137c1f84485891212142714ecf8a6e1ab2766c3110aaa112419544a19422187c50a449f893e13742504e3980ee38e2765c43b09393b2633485690a85207e225832a8fd70c6440f477986260d2c08587910fd50a36407877885170a2c164828c9d8f00f437b4ec3826a3b0a762c77501013b0e2bc805f02e13b0633487170de90d4e18d83528f2320bc3c8435780e20d5a131c1550206097e13182c504bd387e03b8e1e96330b5c16982d516313afe26b82fd0eb13af636c8e628d630a7c35846b7826e011c0b046b194de0a8c53246198d6e14a435846158c32149c30a4ebb89e202ac74085eb03c2217e42f87ab906e1eaa33fc67d0cfe2f5a3d7c7d90f5d3ae60e182069d6f15b40b44eb5850609fc0db445b88b6138a759c6690d5d3ac633485690d5d3abe08680e704c20ac26b6c2f9050935ae6b48d6d0c8e35aa6f1cde3040d20ae3e5882a9a8f040412e46f7812e02f2379c6f30a621bda42acd451a8e191c6a141918b2a0642426c0cb038e025c0fb47c990de0b043ec87c88f7f21343df46c18d821af4542483b887a19d23f4c7e910aa20ea756c13b038e0092755c26902e13aa600b8542829300b40a44ea78f3220fe417883e9d4b04e42c885428eeb19043ba49d79d4a275c33d89d29d4b19f433f8a0a829304cc1b4819700ae05243cac07f0f2a3a8e42a87769d43113c42e8801909a200274fc5430cde138a3afc0070f26214c3af4e9d8266386c0a6485985de0c1a3b4c8590ed2204c28b484b90ba1c3c3b5c76b10953a6e275873486530c441944e998f261f9e42987e69d2f04cc0a44e9580ce02223cbc1b7037e05dc044477f8efe1e5a749c63d038a0b3a335c66b09c53a462a583770b4d3a3e35487429d1b1444181875a9d1739ec28b4e8989e60cbc1f94e878a1a1bac3ac4e858b8210b43324dab85de36aa741c6a50d26150a740c2dd0bd61cea73fc2d709d6140473ec5191cf70c2c73cc81910361f5273bc4f50d361d1a73ac4f10bc63772739c4f90e8902463a187450cd2158c2a1408f812200240474e71809a0cfa737c5d907810d6e03a835a9cdb1b3c3ac84dd0ce939ae28c8e698ea2399e6ec881086b70c6c24b859306b539962a681489cc70bf43ab4e6188c6131a72fc22b059d397627983f69cb7088c1434e59809a04126d5c2d7061535be6d58d671ad21c0c6b74dab9cb236843838daa9cb31c343828da68f83391c3e04e5781c2045a72ac2d51bf5394e18c8137009e0092728c43b09c5393e0e281ee8f1721543c547658eca2102726ce47104d392e2b6804f0681392640787e29c8f21543ca4e458526286a721c5891c7d390607182ce8f3b012c12b81048ecf1d9c3ce4807905e201a1aac31b06a938fe18d83569c7b163c2cb82149c730c6c71c486b848e15ac33686b48ff321ac3fc4e3b832216442ca875c9c73165c1ab4e378b2a063a71ac13903211fd63fa8867102138ce07f80f9004938c60e282189c5f13cc2354e2d86360d6a715ce1d0a3138a618d859706b5389e09c85970321389630d85df0c9d210e21d84708eff210c3bf4e2390ce1fd23c6c82f0f1920b6421882c9c4319a43564e1f8b2e063a3efc82d10861f7a401c86710051db63b687f88f53216c3d447738ee61fd42044e1d9bb6204a402c81b1009386e3f1880f0f35194e27c83f8800b177c3294001800a00042a583290b4e38663ee8855104d2d0e17882f71685385e33e82db0e7138562e986109c27219432747bb8f76213442e4e11838a0852707c1c50c16054c0f84e0d8a4a1bc2705c5310a6e18e2704c5250a4e18e2703c58d0de121964328867106120d63b688349c0b376442b4e038a16187c3a54e01827604f41674dfd9bfa0c226ffc1c503e937f66e687509bf7187c6e8479f8f3e214c3ed4df985ce18343a34de585da37926fbcdd7060d1e1e3ea80d90edf1dbc3c34df5829e0b7c0f74df38f9e1ee642d87b89be30c7418f84e29bdf08fc6f54ded844637ae0e282df059d37a6150867d060e1cdc6ebcddb0f9d20ce16e85e50c9e20c441987730ed21fd442c873b099a375a6f3c2df03e937961108270903f15a41a1464190a61e7a31fc63f0a5e19023ebc3070ee31dc43eb47b78ee21eda3b0c761103e148a6f1cde30ea121ae41b886a9bc721ac3dac8370f691ec643387b09bc310ec2364ddf834e194a6eec64f0e7620cc6edc85b10b1376643388649baf13442034dd585be07c26e9c523104a214c40f4dd185e2142c3a88dcf8616373643288670f99372e20b830f8a061462186c30f056e0c3228ec3bb07e1146e28e84cd0a35) (q (ReplayFast.packedGroup 6 0x13527edc17505152ea63198fda97172ea45c5829b16e12ea6150829317513f760ba837704293f6e180875a9fb30c1c7ebcdcd0e9d3f562ca818a9fa713ac70b4fd1888603b2647c0ab191d217603781889003200442e459d8b3a355a7e7c56702c91ede10387b7080d3f36278873a8f931afc11087c90e9d3f2e338882e82c7159c0b14fc98db21d627e3c16b04013f163d882069f87139c25985129f8315ac2b387469ecb14147b24fbf8386078239ec5eb09e21cf27dec2e90e893a062788e809f7718cc75e4fb981de11427dbc3b907a13ed627787389f671a743a14fb185e2187c2858e129f5f186c3a848019002114a7d6c1811ad93eae37186e91f5317fc2f985429f1b14247c64fa785e21d3a7c7c50b1f1d3e9616d86810e713e8e14f83069f4318843a84f9f844609727cecdd70e713e6e2b283429f3305ec1424f97860e21966eb873a8c9b219432647bb85b61eec39c4f958b22062a7c9ce23080d3e460cb8d009f1f187c3a84f8d8d7a1d3a7c5c14f04b53e2621d849a9f0f05ac1374f858772101a7c1c06f00493e062118e749eff180c3a24f7d90c21fec2894e139c261d42788c58d1e213dee256851a9ef31fe42014f778a160ee47b84f758c521d423ddc7bb04793dce4348ddb1c2d3dc63a887f9080d3dbe16681f09edb13bc33d87389ed7142c7b34e059c0a1ce222bc45709c53da6363874e9ecf0bd47b2c6bf0e9d3d8e70485850b991ede3db87fc900b20144364f618b263c0a3e5c7cb10c13d7e2b581629ebb0f042714161809605827adc17504253d660208164903f0e5440f42a59e8608d4152416f8b0605ba77dc6b30d5a088c77d482f81c608ba3dac06f105d0b0610387b505813d5e18185110eb13d560388ee29ea719642e6445f80de117a777c5311ddd169602381648adb15b42d24f51859e3d3e336822e84f701cc13d818e82cf012c2b5825702cd3aee1c28eba9cdf15b402783448aef026c73744878aee0dbc016854d090d3d360e782ce9e97176c0e74f338a6e149c35945a5809e0d0a243c5a500fd1206243848109c516061c185808fd701343f54581809216020d5c1ab1e650e1e2af83869e93093c0b34f43846a3d0a7a3c0751c853d162ac832886af16241ab4f438aae052a6f2c5591bc91f061dd85dc871b088c14442a58f820a921abc38d06ad0e1e1c383409e830e940474f3f80be099c0b84f3d8ad6059a79dc22305f20a2279cc4d709393cde16f8dfe8fcb15840b247678fca1d9c0a54f35807a0222799c58b0ac2063c0c681671bda0592798c56d02c93cbe020808687f715e40cf816e8057015c0cf802a87eb0fd426d83fa9df3181432f482f8422164471a445f842220ba22cc45f08b101860308ef89e5b1a342a14f178bae3c5a795c5171e531f144094f2781c23962792c59503193c8e08c825e9e4308ac41d4f1f839a150a78ec46706893c6e297860e9e33176c78bc099039d3c5656a84ad158921162c688449e270bf41674f119c161be2787c067010d3c362c78e2c9c6f017c71b4a27894e289a785c4ad13353b2607d80ec9d7711841a14eaf844a03b23c7c78b0f1d06be0d780690115399611480ec906f20dc66b47eb88ce1faa40fc06b103d38ee28881308f470ef40514007800e1e8a6f2c3cb06512a762568a9c86b3163c1ac48678aee07e242dc34108e1211670586ee906f33740ce8cce905f16440c648218b2e0d6240fc58906b1206e0708eae88cb37c4232477980c21de240cc2dd1d75203e09c8e3a8b030c6440f426984d21602406c3191d91202e0998e64828f04cc0a3414d826605320a2c1330289052e099814a864b0c44192432786220c9a196c31106591f661498de482e704d40b9434b86260d2a0b7c13502dd05b609a816c8f131f643c447fb903620623f8c81b0ff51f2e40d87f08ef71f2c3bd4007901e001a404c80f10111fbe41b87ee8f4f20dc3d34785906e1e123e2c85b0f891d8e42d87628fdb216c3f644d590ce13523dec8670f791f1e41788448a47208429144d5901613523e2c80d09a90b063e382c08ec71f1416040078ec6001a784c5370c213b460318ed086af0c6c1ab4eb7826e3ada737c31d1cdd39c618c8e70839f04ec0e7418d827206320c5c13903150f0618e83c082d304dc0b44167826e059a0b1c13702c5059609b8164831304e40c4433f86320cfa1a2c31906890d6618d8358845f04f41174445863e11120b0c13702c10d0618c8340867b0c6419e428380e60a0a735c5931cd53a1e17e8e869c4f01dc7134e4b8632392a6fcc4f91bf1207e1f1834086ef0b34165828683f30ddc40f41f383e60b1c0fc4f07871238fa782c6470b413c0e0358e3e9dc7163c71f4edb8ba6183a748c5651db537b617c8dec8f4b1f2c3d24e37833a3b8a70cc00b0195207e01c8e911c32207a141c139050638da780c13904fa16540c54ed582723b5277fc8130fff216c3ff481f8622152c40f4efd805e020277cc3131df1119633584e301d21112072c0e509c5116e232845a86570c441954171826a05c2771c1350af23b8a77dc2e3059d0646039813905060642015c02b01013be623c834a9def01c47164ed58b2a3b5277ac5d509c538a60f482ce905701dc71445a58ef620ac2d24ef390561dea411c7a50a461f2c411445988b2138a735c31b00ea125c1ac47e389e6) (ReplayFast.packedGroup 6 0x2d9c17780c3060a1f343d8820703820c0c85e45a185be0c040e28def03e1051e148835d0b820c343e98785028d151e5738b0916160ee406184110a0e101a0a3d091055a1bec16f86450cca19746ad8f011aae102c31585790a8e0c0c2d08e01104e391c0a3819f0332311c06d8ce5017e056c478cf0f1c75051e0e888f1028e409c0ae8ce4a1af01241a250d58036045a869c3e9086143260328e3aa0c7418c54750af82d63412856c3b5075601ac716506385220b5c85685df215e432430a830d0f9e376c39b873b0cee139427790b5054e2ae41978101201211c421e8f5720c63a32868c0cf18fd42be2ef82d705220c343e78ddb0e7613bc39b867721a242bc30a50d18bbe0b5c1568291061a1f3c6ed873b09e2139416f90d11e0214441818f571d1a37c4700871b0ba6355c76c85670c1633940cc8b08a1a30b7c18081c51bd608fc56681ef0176433e218841b1a95433619783f0a16b42d4159822305fa0b842888f571d1a0b3c77085db0262432e04e81cea16b0c04159822305c214447ab8e8d059e3b8485a50c985ae0a4418690c78f9e376c56790a91eda431655c90c389e642122a9c14f03260b7c0e890431ab607cc0f88ce5023204ec0e485531eae3a3413081470b1a19dc406879b0e7234d472484f109de0c92860c58d039218f285fc2df217b07c485dc23f059d42b685690b2a1731444181875ca16f040409150b5841e04c2859cacd216341bc52050afa1022ae2856c291215a0b7c27d80bb0246093c0f94f019a0a3c047ab50ad861a1f3c6ed90ab85ae42a656690831559429e31b85428407070410150a5847e07da851c6e30a85428630d8650a13f02ac7dbc4111f6d41b62f5906ca13b02ac06c509b83921f0283cc4c320f142661768df6a12f0cd42b7509585ca02ec0fa509385ca02ec6ff50918c661972847c2d71d02206443182bd211b1dc4185508b85f60b3a844c2df029e410c130508789c20fc2842c2df020202ec09150838bc63f32840c4c3020241e283fc157037d41f60e58f5aa0f70cc42b75079865e11ba609c2d712fa25ec35086911826218c3b88dab06162dac17582ed1776088c83b85d705c20b3a83bc5430dba060c143507582ae150a839c2cd03ed41c612281f6a0df17946ad4c138cee1a8c60987388dbb1b4c36e8542a0db02ac0f0506b82ae06da834c2070f621f32609c4ef1825419e0a781bea0cb0b7c0ae9055838a07c281ac62d0c62150a7cbc2d71f2d3f963518fe49fe715a47f94fa185ee3e82782c4f720a915ce2b98f048a93152481a5005881a40126f1c50b1bc53e2e16f8f8a80570e040154059834a01626f2c0331bc92a7625b8a9c9ed30bd47b4504585c64112045c06b01153d1601d8f4482df018c0b74fa589de3e9239ec2dd0e793aee0268eba9bd30b5c6f443eb8ace0faa81bc249206d3c762b48f1c9e63013c7984fe989fa3fa2410c07710413ade0278eb6a0c7163437a5061860218dc0bc8e108fd7048c3f58feea0bf13a420f85189c97392c74881eea0bb03fc0914fe5844604047f2505b8ee236aa6b6c1751ad93da62848f68a0b30b541824ff3867a13ec7f950578a0a145a82ac1010d4611b2827d04f0a86089c6f55053838a0c043198deb20a308947c1504f82f218c4708504d8c663a32825c2990619412628b90479cce1d3a7adc2f91eb5411634e8740a0870b34162814f03e13e0e10a8219012e3e0a7b7c2df1ede096a820c2df055a053c7b78f8aa07f0b5c7b6503d85960b0c30281f49f37013422d8f9aa07718347395039860218cc3ab447b88f61f1276cc6d51db1409e18185111d1a1d643178ed89c770c0c71d43eb808e07b40b443d987b20fac27142758ac6409a139c275057609ca81bc0e31e9d0fee02b83fa81170e3c0454f1d809a3c72782c5471e09395e01d8559065532560338e569923324464a819718413a8e2b18ea2a06b15d437e85a68653156401d83289d2f00ec2ac8e969d530f2c4ee4e4d80323aa2194c3291c363a5a405ce4d101538ae715873aa067011c2b381ed02c940c62c6863c811700f404547958ab200ec3ca8e968f571eac3e9502f851e0aca816ce1b06513b3e2e98ecea0571a3433a50298d1a1d0a7f2c2a904b9121e0258fe480b3016424350278ba63a92812c15b03dd408e34d8742a04314bc30b501f9d3a0ca20bdc08302f606f2747c4f505c63a3a80ec17702f238b280dc5f10bfa150a80cc5650ac611a27cbc4eb1f2d405e28786df022a127280ac2e909fa3fa43a2868d2005404e18487d18f7e1f42808c5d909c5403e09d813904254036087811300493fd6216860109f210ec25e832f1fea11a428e8e82a017127c251843b0995402621d84bd08d53f9612b8fe4a00f072c10c500589d23eda801c5fb0bde150a800c6950d4e150a7ffc5051eca399c28b4de38386030c6f14ffd8a6214943594de385ee18a46f14f6585ea3d927fdc51b1ff303643c4c78910393fde03e80dc9feb16ac1a683aa9fe715a43f583431fe302dc09141e389c2137c24e41df83c60ae40ef4fef88660fd26c7cd1b1a420de461b437586ea0dcc632437f9b0e315c1bf8d8e9fdb13dc34d8fe89fd705d410b4fe985d21d0a7f3c57709c53ef627e8fbc9f7f0b547df4fe58ad605a27f1c30104371b5c2868758842f086c16582169fc318041f84fdf8872))) (q (q (ReplayFast.packedGroup 6 0x1ce427284f11be2428c2a285b702ba43ca834cb6705de36ac0619068a22703dc07e8024a2231b647ab510f8d5a097a886cacf053629f2576c29b15d9442e27990cca21303f40af8258a20f0cbc1fa51059e6211ba6a3c2e11a8d43e61518a28a1ef177c39b4b3f80861d4e8268ad284e713c42f5909e8087051c5358ad304e6010c74682d70ea63b8418587cf1bb62cfc84190f7215643e2881cc05207e2ffa87bc2d71dc2431e863830aa1830b7c166824503dd2cfe60d8bb5053634aa3a9cf570ea62b3459f90c110c61dc46d58b15211e17948558d5aa1830b5c84190b121570d7430a90f71c292cfe11182df161b43041674b0985be096c12e815d023a37c42a1404395a6010c746480f8322203c0378e3a80872b4c535814704e6010a573c7b5101e01cc09843e7975a2d641f38b088ca32b9c14c8b3e80870b5c1ae80430a8a16ec35090eb0db23b84328830b0f9e2b345208ddb211e17948558d5b0662159c87946519dc20b5c0ae830b0f9e376c85583ed8c1641ea021c0431c2a42ca021c0430b8e166c30d82d71eae1b647708f9507da0c2c3e98835083619421f6cb65176a2c341f3c16b053233e2021c51106063d5c73680430e62130c7ab86d70b1a0c0c736851105be3b4c31e81c90bb20b3c112844509c604840fa40438dae163416f8e0105ae19dc35187150086150c48a8df11b5613947ce404385be174c0e485d9059e010c1128247088a07dc27183ed07ce42b2139c2731d1a2b4a880c2cd058e151a87fc177010606ea87ec2cd058e096a87dc0c7004943e66ad8d2b0bca2c7c14d8b2c9ceb089c33a427395a629ac0a38272964f096c12e804b02c909ce59383c30c6a09cc1ae8e750c2243de2a283310ace156c879cce51a5634d46ab8f450076068c3b34e7584e642ca593c61b04e60b5c30a843121e6106c73a8b270bca351287ac5e5164d43ce601908f165539b611386911cd943c61fc839707ed09ce1398e8c808710c485680430689418e112802484e709cc18090630c1643b2831c6350c6e186c83150ed838a0b7c27d80bb1bd607dc1228122a0c70c0416b90930bbe37b48318973125e106c32782ed211a20e2875c6a10e51418e16f8deb1c02089c2a14b2989e213bc5ff42738c6a18dc30d81c505be0c04139860f0ac6057412f811903dd09ce0e282df05ae07c409b815d1bd6089c2a189731f0225720a3c147151d09c6279832f210e11a20a3cad314d6418c0a38271209a09cc5948e8ca17b13ec0914b298bfa17c4317851106063d5c337c2e109f638046f88543044e19bc16790e109c509ce82690ed0bbe0b5c14890eb217a0c343e787a91bb609cc39d903f09ca13c45948b59164e04047df82e121df029409150eba09a43b42ef86550ba618bc30b85290aca43ac1488f5705ae42d41538ee10dea0c143e78ddb0e76438c2728101201143ae7ab86d721d543b632b8e8ca1d71b5438e90aca1d340cc13050a38dd2428a873c1cb0049010e8568009008638b41d94b2997fe3a0459450df842a437c10c50e585c2088c75c50e187760ef40e74f1f8396087275cc3010dd21b8c2a3ce011e3e0b3a138c2d715a629ac83181470522438413882a70b8a0ab477083050fa61e142a3865f081610b487182e1020213dc09180a501b2290484780c316b1151e31582d705220a9c77083050fa61e1415685c50cca102c216851106060b84871810109ee048c6f880a51e320374167807b047e089c0dc83351d4909ce5b38b2d180a070c83642719d1a439430d82b305ae0a4477083050f9e1ea43e687bd1c463a147ab86b90dae151c75c80bf1c76041c873827104e60afc0b58b1520da2d62873c0c3167d3b861778ee09d730c143e687b114b23ae452050e5855242d2871d0e3211e0c346028bff0f9e376c81f50e385ae2cb458f8b2905da37dc81f50e195a629ac82690629dab01bc76a50df80de063a86dd08f1559051e0a38a8e9037053c0dc41479036051a85ec5c10cc53b861768b3e9037206c7464ec1803e032a40dd0db0c5e18cc32b865505be0c0c7ab8e01217a38ec13f8ee106b606440a781b90106437c1d5848f1d82206c08b50df84fe17cc18c880d1f52206c3708116a17b0c0c7ab862f0c6619542ff90bd0f6a0acc0a781b90106032c04e80971be9437611382cea1b718bc32b865505be0c0c7ab8e010d9e1c747d490bf86320c6c1d54335866a1aac2b74def8a52149437a45a1a0e609822a9c4f70245051e2d081470aa637bc2db85c50b5642fa86cc2cf1c0207242a150bf8a220c0c3ae8ee102620acc85ec2df04461b8c16781c703923c0672680ca9bdf168416f82910cbe102c2168f01054e053c0f881f3059602946f78dab0fa61e1406c80dd017e01ec71d81b90a2201cc4074def9bde2d9a780c65f08161684148830d0fa61e1428883030eba0acc181851105be088c13f86e30dd20b3c09881c7039202fc06580d91c9a0294585c15d03e5209e6f88eac8aa71684317862b0a220c0c7ab85530b6e171485f8ee1038e04c40658e4d0dc60aca2a9c35d0cca10b4332840b05ae168430d882705222c2c1538def1b56375c2a94def85ae2cfc5ac82ed09e20c243e78ddb207e1ce45ae867702024222585cf57060614441488f0105660c346ab8e8704fe1f343e981311c461e1405f8547033e036a413c2df0522) (ReplayFast.packedGroup 6 0xa4487c912d04463b04111808f159a28a45698a9f05fa1b6403e859f21720a1c62085910b9906a61188043011e0c343e78ddb035234ac1548551188e01f451441a989760c343e987a70462010c52c8acd145229f454f816b00fa167c0d44bbb85be323c05d824f03dd15ce16f90a90ae6093c64744bb89762b4248ac2ff1bd51d4e2ff90648977245425d8753055a0afc09c81c505be053c0f885f30bfe232c17f904e8ea724540e282df0976053c0f885df1bea02ec89782d7221a1d4c17883090f9a1f3c6ec8ddb0e761334278874f175a1afc6024753922a12ec897910d038a37d405a80bb05be053c0f882310086392c5dd82ed05ae37dc3a94bbb925e24b48298bba8ea70b7c0f885df0ea52ca616f81f10bbe0b5c18687cf1bb61d4e594873709ee040433b847108de10ec26444bb922a12ec2f6cded225912ee48a8ded122a17b416b830d0f9a1f3c3e98dd91bb61e143a982f109752ca60f781f10176177c594873a901302d40f744bb838a0b7c5148a7d1ed22b0c2b9815d02b612ec03d807d153e17042609139157213bc39d85df1e6e42540528345076a0ec42058e1f01b202fc2858faf042d12ee16f81c50ae612ec1278c8f155a13c439d85df1e6e029420880dc8ae707bc0f880bb0bbe3f3455644bb95861bec61b808f06ba17042608d231a4244e428584bb15721d4440484ef105215cc39d47538ea624522f6cded056617b248ac91515a142de36f8b3f822a0a2248ac2d7122a053c85b82ad0b860afc0df8069222a04e489e8b3f1c6a03f407b8533004a3ab488e50b7922a42dc16b9115227b0a9c16f814f044609640808f8b0cee1ce439b84f109de177c5ff91358176445a85bd10d1dc2245416b83090f9e376c16b8acf207e2ae427b908502022ab4278873b0e72177c33b9088922b245452c8bfb85ae0bc45fcc30b17e71f346ec8f7497db13dc85b4915945244d4111823100862fb41548ec117e624545b582fd0db23af473682870c563a925f9c2ef05ae44f41854beda1f20c3452c8231008644f4514455184460b5c16f8bfb17f20bf481f82cf17e613dc842810102462fb40f284f10aa2098289ec7d30f0a44ca89ac2d71dc244b418287cd1bb244d47ba8a58a27700240c4513988763c12899ca9f00fa44ca89bcfd51c4e0624039849ea26b3b8416b912d22630c143e687b1226144ce061841501b544c652c8a7d14522b4c0b58e8d0c36030c1044f95811e296453e8a2915a62a7c0b58f9500fa30c2897c2f9038a0b7c0a782a702ea07c47088655036d44b653e8299145144ae03e8a9e901f1444181880ea25308940708258a24f0b5c39c51258dd61d7287cd0f9159d448e34e8fe8a243180c822511f98fe033464e50438c06410a88ec0b11be9446e2c686f8a0e70b7c8398258a23303346275117829e07ca603c5e7180d440e350815704bd43ee30281f2a04f3a34315902698233efc16a87a9182143de3d581da812337c404850f382aa0962573c6070e8d203e4078ae721713e5618185111f2a203c85c50db8c0239ca85ec61b0d7242e27bac50b1ee941461a484af1a7103d60ba828681e70b241669050800703d400180f2a0d315b47f3c4d909c20fe27dac5c30cb93d3609e90629e47071418086332072437c2ca8e109df307241674ec185be0574350825a9d6b13ec27b91029a4f186c32f4b3f85be053c59f4c8f817642f22f6c5ed1a5530463e7830a8f5b0b7c167825902b63ab23b7c0d90ede1eb25dbc4150692101259fc25904be410c33b90f687cf1ef43d8816b05320f9a15fc5c3029e06da0fec2bf03fa09ba587c2251bd52c2606490fa95db344466582671ae125de3758288901b3a043e5c7cb04e51f7e07e8ff08ca301bc06545ed8bda2bb458745ed85460a645db43e79f0e0afc100417b885a3be2021cad314d6051c0218b3f02f617b41f345518cee1ce21f3c70d05c20c0c746862b07ce006c1128f4c87cf3d5c36b83030a223a34573862f0c3639b42e082e11c023b8416b85510a561a8439884c3088a1f7c40681b71a56290432880c30386081c3d987a920da0f9c80d8e848fe31fc43ea480d82ae159c74283e7148217ac64747df8242138c2bb83dd1d0917b62f6870da21a34aa2f6c30305be38042888e6d1d1a18ac31785ed16121a8481380230aa117b61818e6d05be380416682250aa21a840ae8f230aa515467ab86d71d1a18bc31583030a2239342a881170261154e16f85ff02ba07da2a8ce8d0c5e18ac8138e4d1d810cd609080bb1fcd0636039818c82f7154c85c86e30dd2144488882fd044605ec1708e01059e290486d842d21c213ec6f8901b07ee0fc408c8331065e0c96356825c82f742e437186e90a220bf411182df1c020b3c0e48b090cee203488890b905fa0b7c7008223059e072419a81c703a219141ae8325054628a42e2814f02f63ad40658e3a864b0b5c693830d1a361f3c6ed87390e6e40fc27885d10aa20c943ef85ec866b0b5c5b389771b56428c7d587cf0b6e057419a8ddb1f6a30422a9d0f30a2218ac30d911105fa088c1708e01059e070478c81cf003e02740508131022a41a42a98f57214616dc6ab8d2b0e1a35522a9c4c708b2154a879c5110c5e18ac17e822305ae0b7c7008f570dc62c2433b880d21e6445643187711b562962879c2fd05be3804288862b06ba)) (q (ReplayFast.packedGroup 6 0x1cc1094e4b9ada04947f54c79808a011c12f4c3d8432084c2c8818e98430b8c7d94b6ba05a052a5b3c4f31ca12d8e56881471c95027604e8f4a814302848a882e31e2d2d76700809096b330f461080cd01a231e258acacf1f1a2b0a048c4fd1f7a02442e98e8c82fb13e473985f50121028656880a122620a9c148823102fa1d240a38a8f061a1f4c3c28a59226628a20bec005014244c417d82a904460b8414882cf02fa0c343e687cf1bb2376c8a78b1516d62d9c84782f11f1a40fc5ac8eb516c62d74870850f1ca144c656880a1226245443a48231028e45528acc2e122ae03f401e8122a2af019c04447df89f60b843ef515581420a441708a59151e2b3c54f82d71dc20c143e787d31bb61e1481f8ab917da0294061841501b144c656880a1055a45443a48291151e0b5c7709130a2a7023c6235151800a29648a7ca411bc62b4a706c6691c1a1ab24bbc303022a25da402c80508fd43ce17080fd21e5451616a830a9a8f1aa46a350b78b8e0222854c2fb216d41be6f884fb12b93f263518d469f2b1a8c27b914496932fcc2d2825882fb2d245928de317c50286170817d01423c5e27e8fbd06063a3470085d301210286568817d000a02847468f570b1a290476987b3a0de2b32337c2fd1f910286547817d0e92001417082310a220c0c7468f570c5618bc61880a1101e2b4402187b309f619bc78b85b902ae06ec03387df01113c5e8968f9481433a34317862b05c20c0c7008f570a22088c74386e3059e3c640e78bed0036007c05084450a86138c08e8bf384b215ac12e47b394b2070c177861b0f66030c10347b385aa1ecc3d4906d1559121e33b873082fb2fcc7f486950d3a3ef42b18e8f09fa00141708a8f1a564314465910d04460bec25d8efb1c023c5c2eb81cf2002048c005817d090e42a23d5c7ab03c14536094846497e72b4c52c80051bc60bdc5928bf3165d452e17b80c30c52142c20883b90f6d2fce5f98daa89770bec25d508b8446422a7ced11d09de3e728a4c4112139451e12d82cf027e07040ee50758202351c12f822720e945160808de0a287186c331514184b6159c593513f815617ac0ef513d89f218043a351398ace3852897c1151f5d4476178830a9bc312fc6f0511580ca021a87cc6f9091e38a6287813098671b641444b3f84462cfa618c0051481217e16e873d10be41b2612c50f022a04c22a8c5930de104ce2ca86f08183068c680405b986230940d18c32800b00147f4800500b643e417f8e2880b700142a8805b0c1a44d202dc0050d4e1aa416f84fd21f2094c09180b5068a15440a7819303a238a4093812b19ca34d465a8cc5193a296409983111d2e00ec02d80df018143e600286a70d2a1aa434e8551029e0b7c87c822304b22ca407b88cb05f612ec7568efaa1f30014547869d0e1942162888df09f23104466ec0c301b11546002855119ba0acc17d8e2899bb448c0024ccf999e33747c88c40999f42140cf81a5199d209e0948111021a209a7b8c50b1ee143b68008025030e04447d74573838a15cc864c06500d2084a863c2cd048e07c22a8c551151d02467ab8e8d0a22163404850c5a1f22a3a3bcc37b08fa1de2854c1b7036a16cc0444e2985be13f47f48fbd04a6090c7148122a113311c682819719c942166138199185d41963018fbca0a70b7c0ad8808a04b14cc29c86388b97162c2e54189802606227e6c4410da21a4473a457385be15ca7d7c22305093e6626c812280cf019c8644ee7823242223afcc4700ca3272060c0c10ebd326e88f8c4698d7033463f4c21984231ac0698c9a987b308460f80cf1879392e8958a28984705ac14e8cf89827308c65481a71945303e2c386f0980b09141674bbb9a1230d40d08cd496cb137c0984b2985be056c07e82588fd7088c36c82868f5b019c08b4005800a2a3a2b9c573010d1e9e0ae8f6e8bdb019c78785cd801a045a2e4c1830429167e034818e8ae73b9c81244bb82223e62002c00515a1080e8468862800b0b5c00284bb035337ec56640f38892358a002c1a9038a0b7c118804301e60a44002814f055a07c45dd8e4b165103ce11880430352071425d82df000a053c0f88df5017602d43cb855b0c1e14e429d852f0ba617240798deb1f160c0460940058352001443187710bda0c32002c1a90bda12ec118804303520b5c18687d3106a2b345148ad321522a7c18090ed0b3e10a400241a985ae12ec16f81a905e20c2c3e687cf1bb61e9c1488203029e0ab41538dfb0f7a376417882d716ca306c5da85cd1ece1afc08084cd0e9a1ce40fe86770f86087c13042038f4e0b5c0d484bb05e20c2c3e78ddb0f9a1ec43d682a914b22b345148a7d0ae618840b582028f5b06a425d82d705e2431a3d3c4bb05ae06a4178830b0f9e376c3d385508b9b306c81f8c0e8aa30b7c69590f9225a232c17d82231c020b3c76081c90dba0a24088810d0f5a03f475641a989760b7c11880430352053c2a88223054e3e2c12c810105ae445433b87390e6e139427884ef0bbe2ffc05d87ea8aa306a40a784bb05ae3b842a8829106161f3c6ed85cc8aa33b8425d82d7060a1f3c6ed81a9180a0ab42a84c059dc212ec16b83050f9e376c0d487a7829e173685480bb09f6421455c84ef0e761ce42ef867721fa379a2a8c2d7159e42a481f90c4835308c402184bb0352) (ReplayFast.packedGroup 6 0x29408c83e907de077c3d581c1059e090c65c84b51ac600dc1ae855916d5257630984310f661f741218d70925f0bfc49f8be317ba106c30f850b1c260bd45cf8223054e12ec6b6810d21e6453a481cfe90d4e1a541718fbd21b624bc00f80111206257405e80ab18fd24be17182ff1c0213f4801903502f216b48af821702463b1c37b815503711eae16a81e0835b035405082ff05c638040488ad3000a03547478fbd0bbe3fa434e82e309fa24bc1298123014a2a3c35380a105fe1a540d68efb038243141788a4120b20b543d5492f814203547f486a71d1e0bfc34a869d035a3bec0e582e304461f740028e0109fa1f2c09180fd01ee232c87641ad81aa0b8c05082ff1c023fa434e8a8f218a02440d6485f85da1afc2858fd7061916562ca828690330974025825a901b04b46f88b088f9704645a447b388361044601470d8026002405e44b5899612d43868d668e7b0b8c35484f50e8d1cde27983f909c211c2386c41b0e1912d65678ab9096a2a7a362d10d151d168e8968a8e8b3b137409845958b2a14fc29a86ee8b2b1654377853d21ce43722cac5330b1a3c7c0124359833a30d20eac5eb180506c60e580b30f4506a605e8122828f075439b40d58142001411883590522035417c82a705520b840a38a4115a22d8c54782f1061a423c3e68e010351051e002835901aa0a9c15490b506b20354170800501420be41118e01059e07045698a4115a20a9c623808f0552028440c81b115e62f7c0a3859d17b906c6154829105e20c343e681a99bb2232c5568b15022a16520a3cc47011e2f343ef842d010e352c3af806b07fa350206acad101aa028417f82e106b208c40d48749209a3a340a384331a9603442088c9d041e0b3c39e8aac83530d640d48291151e06b618687cd1bb21f2a06acad103520354623874906b20a440028231028e456427d84f721c62a3a06acad106b206a41598193188e06b40d88ce50366355c2a68291000a1ecc547830d0f9a1f3c3e98dd91bb61e14569908f05ba37ec75a8d050af204d405082ff05c2380417885a3125e2eb428587df0ea2035430d82168b470bc42858f670e9e1d444ba85a30d8a18946e947cb94fa2b3c7b58ad28f672c9458f8b31165a0b5c178850b061237347b340d585c202fc58480d501ee43ba0d4c00506b20ab414882310f6629045688b6305ba2a3c17890590f9a423c6ec81a914522ab4895850b085a17048a187508f672b441ac82ad04621ecc3a4814722a51ece1ac82ad0f65165617f850f0262032406387df0b2a009407b8fd08f67001405082ff151e290453e8ad305ae44748478c470f9a2ab46ec87df1ed23c3c0438ac3019238a22cec59d08360e9c6a54797897a10ec1f2c32f1c5d0d6656883e501420be411182e1000a08c454787cb0cee1ecc3a4851100860b3c0e083591206217c8374359844625dc3e5879702220b8417c87dd1fd6132440685631d1a42c41ac8c19183641445fb480d85f21e5c1708223022218cc72590b91d7244248a847cb8f2e088c08882f905c2097407e80f7023a453c2958b271ada04a46f847b384461e5c16b86770f6625f4178911d0f9a1f3c6ec8ddb0e721334277875112ce186c72591328f67088c08882e105f21f747f58d2b059e43140e58d6d21e63c5a3cbc2f90272403c0928fae822304447d643e587ca2b42386c41517ed0f968ae83e50e1a30c400280a1151e0b3411887b3211e34ac30a912d0fbe1cf410c91391c2a42ac2ad87968e7b04b42ca470d87ca457417080a1000a1f74386825b148241dc3d9470d800a028417087dd2166158e2b1861087cb2b44050904d07c91656112813d07861f7c8378b0887cb0f948ae873d0b2a1c3446580a10c620894113813d206a16d43bc8b0921d51de607e815f82be097a2cac73d07ca0894166813d22ba02840028219025a0494520870d0142086406480c7000a1f2c2ca8b09211e41ba2cac21501fa097c72981550082437c8968e1f186e15c42d48595198232c468d8d1d1a4634a406f87788f970864592893f16121f7c4068bcc8e7b1c3405083e5044e04f400286a10e7a186c81a8a41127e25f416e8dd08e7b0f9433b80a1059a089409e915d000a0864096873d14821f2c406906e8f970b5c05082190d4619dc58487df211e30247ce8bfe8e7b089409e8b25127e2c243ef8bcd0f961cf21f2cad107ca413405043e587ca1c363868a8e87cb457417080a107ca097408e811922aa18c487c853d0a56458287cc00522ba0f94170825d023a04648aa80a101ee03f47e4825b026e2c2431891630a5216d4875d0eb21f21cc28b1c63104b604dc3ee8b270a86170c7e690dd0e62072c10684c5226200928aac8cb05c2096c09b825d01ee03f40508005161208648038217038200940bb807322823cc409884df07f2455452043e581420b848ae86a10d220f9431891619196151a1f2c0a105c245743ee800507c9457e8ad80fd22bd0f96465915b0d221a8417085430b521974331861707d20f943ef812322bf03dc5849007042e0614012515d85fe02828adc13b027208528aac8191559454617090e101ee453e01281cb059d44ce1708bed02022d22898c0830379438612c8bf302c941de2b38610a05b05e410b4feb84461a8434890769f6710ec25e84f3065e11a27a5c1111e2f04340124e51987a)))) (q (q (q (ReplayFast.packedGroup 6 0x48c01284d901d9185654584b31525173654e8ac709562a8a192c25d0cd22fcc19245a38ff6146a214c849100611fa085c2d505ae26fa078c10b0f1e03c21fdcca118960334641437780264352168caf905ba2b8213bcaf715e23db457c42078d1e17320bec30302f9075627a8bfe8123024409841639e62058c35b83f4836713d474187428323156c70a402b87f61dd401541358ad61aba084c1191fdd029e155817506ee3d6a048c281059d010e1569102800f1a2c0028007008644442d14043856a43146954007800a010c5b190b3008600145b18091000d02760a8880881230b943458e8d06063d5c13b8d2a80871a2c181800705ca38040678e8d0c3614447ab893f159a010c70790ce8087001434591111d1a010c71d87b51a0a33140488acd0c36033c00382e5151e2b445358a7d14b20b5c49790e71f021f3455c8aad0f621ef4103409184ce29f2021c68b0606086c888800705ca00140678f571d1a163430d86b90a221d2408382811df20b3c0e28191127e2da487681530b7a06dc0dc871700ce32543d68c8f001a02246728d5f196a2e5411b896700862df2018c4f708d5001e002868b019e3a3430d83031eae001c5b18d2b0562027413e826504fe047c08d8d051c7631fc05f80311aae06cc62380d315a229044198acc8063331465a80df00be064c76187a10f220422003c193000a1a2c7ab8e8d0b1a186c18191110436024471d80bf0f6a0754168811f0236331465a8d0518fe037c09a80311192290421480a703f603240038e2d1a8110a65478a6b14fa290452c8ee104420f5e0e182c083ab1a2c8888e8d012238ec5928f570d9e0c0c288861b019e24fc0028e01059e43d4071801b002a03ac56680cb01aa07542de84fb1aae048c27183dd07ae356c3258d4a819f0c0c1748b5c812304940c9868b06061bec888821b0122047c08d8c9d223e31fc65a8c47019e019c3d68d4b001a02242e383a5071e0e6c6ab8d551a82219c69a40918d1625cc181821b22221bec0028f570502041c0c98e8d0b1a186c35c85111c020244167893f16d2176c87685450b7a073c0fd820d06b6355c6828d410af205bc32088250b4e0d7421441d58c2a075421887b31a8925ce009801b172d24fe837897912e642ac49f4b978606444410d8116901715e440585a6972b2e7c5dc90ab17592da65ca8bb492cf2e5c5b48be105de0b4c4b34b9597ba307416b8b9485030a0487c50ed8d9e3b647268021022d2e565ee8b9517ef0bb44b34b0d80162fda13bc27721da2c3274fcdf11d3d442630486990e81441e584903082fb38040be50f981ce43d204ed0ed013943d6338822ea1df0a5c6bd50ed84ee09fc167820f1c75027613b827f059e027471d50238a16030c81150eb89ea11a2873c2d705263e946eb8858a1c716bc1d8505d85ca323a345cad320ba1a2a85bc19f1a09168e15785a31a55417656690b1151d3d7e27b82e5016a417275bc12302ce07ba39bc50f1d9505867af81630d6e3adc0b08736a16b07fc6824b6396c629aa859c2b11a55301e169823c965f012c0f741d583aa301c5974edb84523b6a858c2d31bf5208e092821c82db04d4411816ca1570b5c7c050a785ae1cea83bc6d10882126282cc6d10db63ea2828c1c3229540ee2788e16a053181484a50238c521042809c04702453b6e1558d6c9657382476d41d583aa178c87a41d583aa2caa3e8c2e7207509be11082ed125e1f44137500f85ce40a27d6c2e7059d383e18081c5059e383c33880d4885310a42198d4a9f3b054c0f949678526259a796c4f307f23cb41fb497582a606da34fc69f12e92cc659882ce9eeb027c1e04f6b803600540654f6780e2213265cc6d71971081e27982f30a220c0c7468f570c361ae43ec81071c7602fc10381c1059e2cc480890309e5b0cbc2194f1f9d6211b278bc4f309c60f6c2384efb8bbe07ca336c66d0d5d0a1e11582868477088411d4eb982ea0be47084dfd85e237f275ac2ff0a6a14ec31c915a9ce742dc0da4e53845a0b3a104c2091c21392e1698cb09c5332d408c8c7e9ba7171c7214dd1826e04e40db4d2989ea408a208c3b90822101a660c0cb026132e625f8eca99630bc464cc2a1061130d63e68dd91f1930c620d84028f0f1e1c18641d783ae1f0a612c3d908d1306627c8c1896c72d8c5474c1b8cd21bc260cc6070e7f1a6439f4c0985fa4492601c4f91ce61d0c2fa86071e592ffe34d873e97ef00240654be3817e2f7e17d8c24800f018c003816e979b171c0de4b6b9eb60b346b64b6385422b3a598c43f087a08ba596c2ed20b12c96107809c8413186c35c874a840b082415e8204963f10b48834b1587ca13847444af39bb22b4c4bec2f71ee925d619c856e92cf404c3ec495d8d3e1a3c06a492f85da0c22481c5250d5d1eae17a8f8e8d8b186c86f468b800a29aa343c00d002a021a2e6c69f0a8516560fa81f1008e3cf228fc31f063211a2022c047008a096225ac68b0a3e1a1a0eec2f11f1d06b616a81dc821b31d488c8c9881ab18d485340a18e1a173405e400581aa0b8c05082ff1c023fa4048869d035a001411182a7097635b40ba8115021a43cc0928594800b001405080d5035a240c17182ff1c0202447f4869d1f7a177c27e8e8f0d4e24bc0c986c5061a1f3c3d4895d148212d409182531a5512d61e185df0462) (ReplayFast.packedGroup 6 0xca68228aa481e70a142de855f0ab616d42b085bb0a8a1c6c38985870e3244ac07985e106522ba480f829916e10ca62f087190b0e1c4c38d85bb0ac216d42ad855f0b7a0a1489580f30cf22bac1498d631aee33a42f185e5065119e614287190b0e1c4c38d85bb0ac216d42ad855f0b7a44ac30e80f28bc30a1438c85870e261c6c2dd85610b6a156c2af85bd225603cc35c86df0db224d42f08b050c3b0a7c69545e18d721c4c38d85450b7615842ad855f0b7a0a1438c85870b6a44ac07986df0db224d416b82f115de2c044a4894b053e3e8c6b18d7b1aee33a43e686790bc617846ec8f450e9a1f6c30e876095df1c642c387130e3616ec2b085b50ab6157c2de8285225603cc49bc6b9223d24d65c7911f171103ce5bb80f30db2149c2a289351796382430f8cf5046a371a49acbcb126e24d46b18d7b1aee33a433c85e30bc23d143ed87610c3a18e46bc40f395de2ddc5cc82951ae635dc07985e30bca2f145e18b211b8a13cc896c0bb07f144ae54382310a8a407c8958a7704460b8412d512b8532288280fcd631aee33a42f185e50076407a88fc2f10a123f5e7eb8ca0850b16d42dd8aa10e3616ec2b085b50abe16f4142808f21f228aa5facd9b1cd6387c66682671a250a162de85b5214a0d8451585b517ea2a4414c8a7f0e261c6c2dd8561223e1b7c111825b050a35025fac8210e261c6c2af87190b7616d46b9912b17ea03ce0798d7a90431c6c2dd855f0e322082895d11f0e261c6c2b0810104bd447e2da8a6d0b7616d488f8aa08f1f14143c78fa6a23f16d454887190e3616ec2af911f053e20866b985871042358a892c55f0ac233c46758ced06f2207c616511f8b7a16d4515482186c20de46278f031ac90a1616182c51cd62084142511d886636a287cd0f918ad446688c8c2d032a313a88ccbbb18ae20841b08c5a9b8b138426d846897df2fbc4fc841d14052fbe213842117dd36e66dc8dc4a213068466f4d19807606548848d190f361124886ce49065944260a68195046a3462686cced1a1a06546b24f598a0a3d62881c4f308d13a7601d8449046a3a7287ccceb0342358a68bccef1b0e36cc68b803b08923a7674e832c93ef109421589f69a2f33bc6d982351ae133ce6bb8cf3032a345a876c6df1c3d429638c8d549c37386c1964db99b7211246c84ea79d4e12d2676cced06c233aa80cc2df059a429277ad0191dea183a86cc50505ae0bc428c8811102620746ec8ddb0ee23e9c39c83090d7219dc148872ca1af0b5c82b8b9f102620746ed8771224e1c0418450d59096449a1e2c4b30cf613c421c85011f86204440987ff1bb6113c39a83c509a9433e16b85e510ca45127c3c69d1f0d431e20b861f1b9643163278835102d42ee15090628b47168c3ea50ab86021d5a840c51b1cf232c2839c97d1cce146a3e0c5f50f8141be14d90639dc23dea352c6070d4a1d1a64cc2d3193134b628084ad0a2d20067d286811001310617b8b9e86df31041bd836f1a591fae15487ea857f0ab415f50498d464202810c2e722113f961708fe49f07456c7c147c985ea1f22715c4eb1c5539a617091131e9a09826a6ca8709622a2a630c2f516791e9e2ae87a698a71414734851696830bc417782ed168126fe51284b114410dce68089bf18a60dcc6304d3b85ba1ce2553c46d08d61aac024834092f32b7425b8aa687df0fbc4bc4c839906265264acc95132934c61418498960f13a42738b06988334c41b28d3a867f353461f81a71a41013e027833e9877141473e4363988230e41b18c3a9f5f138426d846c9f0f0b8c3a3478f8f1e21b27acd0470a313c962828fa69e2714141788e7c9e17146c770ce7906193b2600d800d0179341e09b8d069d8713f43a34e0f875e0c6419885429b3339bc1d74d8985e2214a626c06f189935fe166822321bd2fb61708bec96d32da44ca4b63887e2d8a55bc227156d3516301873c9a0334046c483651b31341e09d81f09a030dbc1bd8d7e99cf13a42738b5699a7348461f81a119b5334627584e712d9328616b911c992b12c44cc4c8f98f21bda641c4ab1335192e17091131e9a192a626c85d1e4a0e32625c4e909ce2802615c4211533109c54c4c298aba158412d4c1d89ce3ffa600c4eb09ce2f5a5ffca8b094e2a325f0c2f104052f7655f84a71591168670e8738809f013c2d04bb985be431a5dac4e909ce255a5d6c2e320021d1a5cfc50520912e561708f4d04ba096c09b911296fb13ec1f84a9d826e2a725b4c4b713412d8e1128ec88c2f14b429d861696bb159c7ac4af18a4a4082563c6ab04b52ade34b883a954713ac2748a0688bb3c2c4d0445788ba115a168c2df21b109de1688276953b04e40da49bf9b2a36841b78c5c867b159419e49798aca435a143c2fd0dc60a1a4b3d0a30eb920ce41984ad09662ada125c24b217524fe1118f1280b724fc4b989670332069402d4973927e069c0ce805a92cf30a40cf8cd0927f24fc4b381950342016a4b3cd07032e313249fcce719a6066c6154867944212dc51645a185be012402685a090930acc8394833958e129c55e4825859a0b1c13048098f6633e468081a7185d1ece3d98c41033a30da3d9c19f0336348a3d0c06d00de3eba3c8ce0120c60b3a3c7c7fb0a311dd66eb830c84070b5c10191268d6f0bcc7c3468f89d613a42738c008c97)) (q (ReplayFast.packedGroup 6 0x139410d84a512ce204c6ed88170f0a13dc2628b970a222f0c446830309fe0c6c18c8131017e2e1421883af00f6036c444889510f2420a5c2c41f17092f1e27f88d096e30b5c74549f78bbe3ef24a7c2ab1fb5220e27f841716e121e616b82d3112a448c43c4425884a224c213894e884b10ac212888293632fbc20f89f692c71c647ab47ef863a0c6432c865516f913fe5e384fe8b471fbc40b44ff8b46223428682e91fd213f44a48fbd0bbe436c44684ff12c6048c05288bd09d2145c40987ed2009258e4a48e611aa9168e2d1891989f642122d1c8bd12c622c4842904d1d1a13dc30d8503081a0ee428c88111026388c6ed840711ae26c42d1903f112a030c48c45a38b4625b25e5ce7906112f26206851884370c0c10d4bc78046006400f8511209a0c0c5cb8cc092c713ac2748962978b030c2084bc389f637c25ddc4f308e12e6620c88809727106443a4b8f88c6048a300c6011f792e3617386030e812d561738f7e960313e458047d7863a0c643028b548f770a8433e82d71c2e1eec43182bb0fad24ee178893a80630c6418f803097170ba40914b8989f230825c3c22305fa30ca4abc319063e1aa427a847092770b4c61a8cb092230b6c6fb8fa4911b13f46f845a392ae2234488893b0842168c6d54b85885622225bbc41911292dd61788b9e96e310644494b5589f644b25a8c8131bb63e92590c4211cf91fae17e87ea962f108428c4b058d723c92581ce670a252c0618e83191fc12bfe2e3808695fb2bac45b46138c2634e2575c01106ba00640448aea8703008c0088319063e2bf408243799dfe11421b6cd0106da0e041bc8d8086d71434271436186c20dac62a4aef8d362bba57ec4f708d12bbe18c831f21d52bae18c831b02e50dc61b8836118b12ba600c801101112b8e18d8d4106ca311a4d8c4b31181259e281851692970bc4184494991ae12b44624935918212cc46b483f881a22f2309cd5308fa330a2ebc5d30bae08621b7c5250a5e184a1b1c36f06c5208616e85e509d61cea403cd430346347a195c03b06551fa600289b08f3f018c333857f0fd21a223ccc42118151d9620586648ec3170485f43ff87fe13523a6c04b1e911a16311862917f919e62c28f528c3b01542af45e189d6436203fcb8b17322ddc14b8bc6805300a4069807e8afb2d5430f8b508abf0dec77e45218b1a190a25cc41f0bc638aa25ac245105d0df62bc85a686d30bc427590d686cf12cc273905686bf1884429435785ba1794715432985f2259a152c29b125d063e16f8deb1df218f20b9c173031e316a142c285054a366c1b48da8854b0db41be8d96850b318c62f836718b506be5dd819b032a30b2045c08b1b2e360c1b88d9a831f360c1bc8d9a82e705cc63183651b1905ce1b0836d18ad022e0458d8d06be36a2045c34706ce022a0a6c1951a09050e0198235029903ce38d8d2a8117361c1b08d96806b4294079855f0ab6022c01a8d9106c2367201ac08b214a00d407982850abe15842a2871b0e261bec6768d3506c200ec6b28d9f1e86063c224879b0bc64432045c587011616ec781408b8abe1c640458d8d0e32022c63187190e3616ec079808b1ae600d42de85610e2600bc1b286fb19e236f4152826517e9022e01a80f3050a16f42af855b0ac216ec2a2871b0e261bec045814302e631a46168c4f031f00ec22482351d4e3d0a0b9c7130e3615142dd85610abe16f414280f3006a156c0458c5702870db41bc8ceb1b26358c37d802d046a052c15287930f320994320883f0d0a14846c18e6b1c3e342c79f8cc68117022c63383791b21022e37d808b06da0de46b18d831b2633ac735802d198e0a9413282671c3e342a045c5e50bc630b46348c5708923a5c01d8e1a806b03cc2de855f0ac216ec38d85870e3206bc01a90f919a60de41b09119185a1b7c0ca8bbb18b601dc0c740358e3235542af8d3502860a1419485e50bc606bc07985bd0abe15842dd85450e361c4c2c3871906e20d8468b84b50dbe167c6868d1919aa39ac035808b06ae3b8c2f08c71192632fc02f8cf5006a099c0ff857d065a1e7c0b944b586c2151440f91251d3a367a194c0f30b7a157c2ad85610e36161c6c88cf306c201a40c78d9d0dbe207a0d7c82101e5050e0a181d51529050e0ea8143148e03cc2de855f0ab6158438d871903e612d40d78d8f1a36348404583611a3906be2ad87130ac21c6c7b7814303aa03cc2af85450e321bec14f829916ea1b7c5c98ce51abe34d46aa81a108920d8419484ab188e06bc3cc44b59a6a35541b88d4a865300ec0a641af900e20fc25c84b508ea207c6cf41438ac20ca467280f3050a16f42af855b0ac216ec2a2871b0e261c6437d81431a9e34cc692910906c206546218d3d1a0643b440f4143828605042f381d90cf206bc30e8d3506e2355230ecd490c3a34ba33ccd8f034230e4622861d865a1d9425a41af835e0cb430e87e11aa220fc25a41af9a3631dc0ca803d035e33ea30ec361065a1f8441f84b51a7e022c63e45e199d633dc2248cf08653157c38987191aaa357c2248d3483ab156c7de40f38ab616ec07981d51f7a2f220eac0f3050a16f42af855b0b761c4c38c8329160607548108c1915fe2b8c2f08afc86531c64389871b0b76156c2af828501e618741948b8d03aa408460c8b87162e2e142f0c5e71b71) (ReplayFast.packedGroup 6 0xdce2c48ef686e3104c20b89f886db105c20c899e86c30db41b9837106c2314257fc21922b6237257ec60d21291f060e687c095df12ac213851a95d73e9470e8fc28abb15747104ae98f12036a571c501130128b6221810f0939289e00d801512d5289637386e102e1219616b88650615286e17484fd01fe3fc24c2c50509ce1da47d2491f894e10e428a8eff08a523b628687548abf19f415090d483d7079c0f582ce8a9723b447f8141123d0df63a184d70eb2380445840578a96015c0cf855f1de60df2225c2e7201e40843a285f702e10cae2ac844b06550d5603883549303139c28b454981023bcc2a4496d8dea24fc377432980920fbc1a285690e8d026e2ea809b07810046008832892d700445ca495d802239a2168c01105a1255e0088bac92a700447a6464b8022192a4a8c011220d1e460088790836700440d949498022444a103c011040d24e60088f4a926b004482c49278022300a492c0111fd5035600880d491f700444ae48e3802241d246ec0111611151e008854691af004488048d18022409a465c011214523160088faa9183004487248bd80223e0a45bc011209d22c60088ed884eb004413a48a580223ea244fc01120691b7600886dc911b004480648898022405243cc011200521d60088ff49053004480d45a7802240022bcc0111c65150e0088eac851b004475241a180223a0a0b8c0110a8500960088024805b15e402b81a1005a21d40b880810a9a1ddc1468e471052052c14b85a690eb015c0d0802d1d8920de71f88038a5e0f02400c50d0dae1d52384c06b1e0d1b362308f268d0b118472c45a189d614145cf8517056e16820d4c4eb0a0a06a22bec4ef100114f63b8852b852624ba014cde50d9a00a228fc6850af9144e01f8e94861f106418743db824611ac23680490ad20f6c1a0447f885639f2212c2cd058e09620efc14103bd0ffe50f8a2d0542286a1e6ca25144e28a21e5cbff151d0f26008828701a90e061c083cb190e0f2464243cb879a0f3c6c243819b46322c1e58d8a86370a7c186431985a64202018c2a30619008e1698fa2803f1af47d340198a1210e4273851310223764401874b07fe11fa008c8cb00461294018851f10ea0044205842b0e122342008c8b10022008c25280310a3e24d441b83810032007c66888791e26238a00fc2d705a6249200cc2e90849004601184a50062147c43a893510f2238c45882e1002213f400f87470bbe23442158fb0802322c4011893510f2238c1788505106e129418d801900220c6446e8cd105ae14ac2e38087075a102c73e452b86360c641d5840b21b1109627e888d003e1d1c091850f21a62222018c023094a10942958935020200c2295c677116221e434e86a311ba238c6688505224e21843fd8b930a31109633b852b0a7a227c452888d084a1ad2452c89f0cee008c21288c1094e143c462489f804614ac29e89490d5e143c44644259162008c252887915de238c46e84eb17c1008e01188b0863f10ac7854023863e008c471431f90ea10941b4889f063e0d9c82b851b12da2ed4205842b160225aa18fc505102237647d38f65063d227e212836911ba21d421286fb11f6229444acee11127106428d44259162109444980231309224e43c88e2884b109443a4705885a1312212c8d705e21414449889f05aa451448c8e8b0faa139c3fd851b081610ac2138705003e25ac45e84248e0b2604668870512a1007e17490db003d224e3a48927112620446ec9065116d224e28d840b20ca2254449492791ba2466178850509d62dc247dc10112ad1c26384893491d31b7c4a748bd89862bba45bc8b111a20774471402380463a32452c8b111ae0a8445248ab8a0a3e8218fc0230d7242e447186bd063d22660528ffa86bf0bdc1af4883993a42d46ae488189663ffa41fc505162d20de2528afc901b19ec69d41a389d634ea060c1a7034630b2053c837014e065406047ef9eca1f5e7338fc28ec3385c2568f7c89ff0bdc31480c31ee106a63b4873a814f33e40cc8d228047029c465401f8046004400f82e909fa448c8328d29020a06a2053c0a709fe352a384c4a515d61d8445b40a7814e20fa382c4c30ec11c0627e869b0a830414091453985ae39f223dc47b08050c7e18d831f115623142878115094514ce30d8d8889ff1c0420580a709fe186c45888bd11c613a46c4431d828231ba053c7091a9613ec38087ef0fae1c2418e8319085a195c1fc87010a6614e427f86430e02195c7de84ff0c360c6c18c8883014e254c5748362814f1c1427580a50a82008c0088319063e1414429851905e20bd44088813102e220449c89271bb2376c3c28aeb0e961ce47fb8119101a1ae433b88e917be11c405384c691070c644a88ae915c634d2384c31d0632102c5be840b0e022c042ef86050e122ddc27587050e751c2638084ff10ae3764384841911311c2630d85050ea20bc45cc470585ae0b7447d47019196409444189188dfb1c1437e8dc30e0235d237ec6fd0e1235f2382cd7b1b921c146e049678a06145248ccd4b123240924b1c2ef0615257e862851a86eb0dd41bf4919923210c244ac31d063213ec05d83f291272e14449842112bd147e27b851e90f322c443c821b09fe2bac2888bc3086222dc444c533063600640088319215a2bfc1d64879804600645e38963210a))) (q (q (ReplayFast.packedGroup 6 0xf9e17983e6803f141400f461d834e18720a1c5570285064632a819091f313d45bb48f78a1e28b247ac30113f123ce0068a2691af0aa45c346a589f21a921eec2cb11ad026e1ee809a91df17e484d48b78ea622da137c29304dd23ae1728eb68f970b843e540a186ee0282473c2f912490cf61778c10809f0cf402748e5859235fa46fc2d317ed217e14d885e91b3141c5db48c785ba41b20fec2f303f91e9e2ad87a691730a444b948ad8a1a28943ac416782ce07ca441c46f1d22300a3fec4eb145d1ede0e29028899b0bbc26684d1080e1edc3fe82b9211921c65e5851690df0074438470186020b3a31dc139176a34140cc8d56823f0a4c1108c06803b00741738e0105fe0bec093812b0e02047c437853b0a6a18ec27e8fe918422c5c3c187171a5521be29d85350c7614fc3788783827234146628d61110609b44854701803a093617386031a0d065e148830c82970b4c23f411f803a0b9c459401d8296047c459824d003a24044898de312f500760cb8b0905d61c043c187851bb21f4c00e9145120d1c060a58b0905d60294456801d10de1dc48a2862111e90076007801d029602f408f90db0e0122b64bd891b0c43106466e414b829614ec29a81391612033c17f812b0c86220c47a414b8296093617f8b08829709340a58601002e007406582d50a7614d409c863d1d1a220c4c18dfb1235093649e814b16120ba40678fbd05d60bfc86d89450bbe188420c89410a0a384a0cbc8f9128a378c58482ff1219065616a84e71e25052e00780170296021c27e8b8b029604e409b88ad16120bac181812b16b2102c45c8197199e32440668c2f184e0654126810d0e423fa245cc8ef11ce239447588f305aa13a461d48ad85f62c22126c017049a11cc45643a785a60e9a456c2b3021918864a0890d0c422512453c4eb10c9228614c8308913b0bec8974821822a1cda3c9c50b1f4d1c060ee897d122d1a2e149861785ae426439c46119c3a34b22bac5031d150fbe2748bc883f313ac89341d9896626020ebc4eb0a2d068e438814b915a052c12682ad0df60a440c98139001e005c09b870103ae1c5c3908723037202240d1869b05d213f47de812307de07e20d1c6770a5a14fc35a8f57034607640fcccb51aaa355c6b08d350aea07e20ecc32f0736185c33241a38a7614d429686111d6a1a2c6ab830d1ab618ec3e78d5d1bb6191c4bf81a31209075e380814b049a0ab415582911fd22084459811f163222844538511060614ec2968017004204dc17682210436045c098889d165a1f340eb8b850c21075e3c981d9046e31bc0eb8cde9043231c7f4882109ee22e446f48219fd223640a5824d055a2c6438082ab052223dc17888b910420c246f087cd0f9e37646ed8f2512461b1c4ac48f7921e24ca46cc121118e003c00e80bd11be20860a5824d055a3fa458c82ab05220bc418487cd1bb222e44108f69114d22e60a5824d055a2c6446c850505e2052c14883090f9a37643a8861b0faa1fec12682ad09d63e5c23f85190bbe102c45c8921122225a245cc5c30cbd20860a5824d055a3fa458c829106121f3c6ed87011bc225c447f8f971042177c4b3896e8e03052c12682ad05560a440078021020a046408d811d116622e447b892d061a1f3c6ed87011fd2248e47b89311d02248c49447018cee1c040d189309173052c12682ad0236046414888b90cee1c0458c892f0f9e376c44e88c70346236245cc14b049a0ab41488fe9163224bc3e78ddb130e227446c8e811171261e0a5824d055a046c459811d0232003c0108923020925664b889591d0223fa491c53b0a5a04e40078017026e248c30885c30372022421684c3065e3714744492392ce3ad4345853b0a6a18ec09c8017003a248c5fa80cb1106208447a49678272003c00b81370b8606e40448bc709860cbc6e2490f920e25ec4c38b2d11a713ac3cdc7d50e8b1fec187424d82961d143cd88ad11a609344598291061a1f346ec88a717de237a469c8ad02961e6c14888d30a5a14fc09e8137000a0b8413086ad161213f417f8123014a106418687d30faa1e143fd830f19ba139c48748d3915a1e6c09e8137000a0b8413086770d52380446c82eb119b13ac10148b3860638023cdc7450562052a3c9cbc31ab11d160a582a70e8907666568c6d03b232ca3a2c2fb0a5a14fc58486af0e8a357a211c41912cd106e1778e8a874f3734658414b915a2ff45c98a9d1ba2064c46988b30b8a0e841ca83a710e22334605813705360a8460f84230296106c6774423883634ba0a5c5590076052c3c9879b0c8239247688f45084634da60fc139083633f2605c41b1a3d300e27e8b8a97fb2a74007801706ba022258bcb17114d1c0600780210e012fd64c18890829b04e409b8ce5029a34aa5f7c8d31eca231a5e3c42d219919263a886490a312f0e63e81d919c1065e09c813718e6307c0cb8c6e976b04dc6724bad99ae30dc0cb8cf8973325f46e688589247248c4c390b112fd183e3078d06930724144c18de3122d2e56149830c972704e40078017026e39cc6e84b85802e007482680ca96ef1a6c6f04b718a1a32e258bc8a1052622b2584c2e91c011d1646988a10cfa2362161c5ef05861d6c26b84df0e8a0b1c2ee42c385860b2c3a284db0bb92c064658e6291db1b9c476440f881e3e124fcc6330eb9) (ReplayFast.packedGroup 6 0x1fa608c8b2f020913360a985b9037d0ae606182ef0832140c2668e7d061e0ae47e288108a2b140c3e687d51c461fec20384d10a2907960f2824a8b4b1fa44d687fd15ca1f9c57d4187874204c204bc2e1012e422a09fc7e7149d025e09f8005012e22244428bed05c2040427b85a50cee061c275891b1026376c69d8a38830f0b8427b810117da22142d28223111a0a4442786970d56026404b82fb016a209c1688b63004a061c14785930dda35046628479151922365f6810105c244cc0f282588b4b026417d822304c2011c0f28f310a7616942388b630a4e137401281cf019204c2427c889027e0014448888d109d224634b86ab0cee222409f800509d6025c5f68fe51122225c69d88610ff6145c280889f11361ae4375870f17b5227e09f80050a0a025c54b489ba172035478c4897812e28e2448c6970d5619dc5f68099027e001404b888909ee3f9417d8223016a209c1688b63004a061c14786b90dd216843878be8827f264c04bc885012e26244448885012e1fa4170810117da0b5c17d813f0cee07e4447c88d10c104fe05282231f3e0984148813f0496079418681c121ee286204bc88917da0b84080888f05460c343e787d51bb61fec17d82231122267427581f91a5a19dc4cd8f9f04c2143c5ef843b0496011c04b8f1703ca02f2448c91b0009223e44482e102023f9411189a1159e234c1868ca11b560a4456e8a5d17e6223c4608f3a911b1fec48d488985c2088c0808bed110a220c7f28adb11362214170822302022fb444188891122225c446905d05460c343ea8ab30ff613a4187489b910a0b84111810117da220c517488d97da0404442822305c22d2414888971106224444480a51fca0c343e987851136223420c80d8911b02fc0688bdf1119226e20c80dc912f0b84111810117da221444189a291230014507488f910a2fb411182e122660114058853a911b2b248318ada91130b84111810117da22144418a94910b2fb411182e1054e43cc845809910fa14ec5b148838e7a1aa4874487d84460a9c87984bb004916961118f9f04c20a9c2d2487ba0ba0f0243ccd7518ca066c68a46b1838a0b1411481f11bfe011c01243ff8d620ffa43bc69b11fe41e444140e587a6039472c44ff8fce134427f4875838a068c7da859490df3b9c88b484185e63f1a414c2f91fb90ed62e0842d0769207e14d829714c9202e537829315251e9e2d8814f1baa1e9c7b781c90d22018a328c211012e194201dc4eb1ee63d92010c03b00411c1e17882d706d213ac18487070e16381479247e785ee10643cfc62910a51dbe274883e838702ac0e1876f118d1e0e16a8f128ecf311c0cd8d048dbb344c1368ccc8c931f543fd87cd1bb20bc428284eb0c92229a326c1dd0c3e105c326400f801e243232ac00f1215192e00789008c77003c45645a7801e2c022c1c00f1449112e007844a8793003c1e44011801e00422bfc00f12b915e600789568ab3003c7074557801e192a2a6c00f12a1152e0078e9e8367003c0d9453f801e2522103c00f040d14ee00789388a6b003c49a452d801e249a23bc00f0ca9035600780d4889b003c47d4449801e238a1d0c00f11b90e5600788d08657003c465427f801e231213cc00f116d093600788b0846f003c45241a3801e227a0d0c00f0db905c6007888c829b003c444413d801e21e209dc00f10e904e60078828826f003c2d340f3801e15e2046c00f0341018e0078170804b003c012406183d60592010ce570ab21d9a00ec3b911b1005e2ef8d26801f00740a6800f003a064c09d8edf001e008400b801d027204f417d828f0e3618ea010c01d032604e409b8021055209e413f811519ca18ec8448d6112461c9440f854b1aaa00de23b8d408043003c00bc01d03260abc12982310df60a4400e81930272005c09b8ce51a0a18ec84480f31abe155c3928ef107420e546b08d5506ba34d46a084490f3d003e00e81930272003c00b8137196a339431d814d211200dc01086fb0e421c6c3928d5f1ac2355411b844d0aae199c34488411c9202341ae83a11d9a34d2010c01d027204dc844814d0c76341467281930a6a14b400b80210b9e3b5c1ae83a9072a34d46aa8d410656018c2c187db0fce01841a5857f198a11d47728d60803b226c0d1813b026e0b940f780bb0a7e2e4c15688b30a760074126888f110a224444b887d10ee13a420f860e8a77226c0d182e5027604dc29f86fb03de04640e88139001e005c29d85c3037202241ae8cb519ca34146ab80370a9a202a307c2d31e2514fe44d81a3026e04ec17281ef10de14ec05d8d070a6a04e429f88b31a0a248c17d812702560bfc3788cc50f06358432b826d1a9624b443d8421125114ee29d852d05ca02ec307437f8ee232821bdc5e5082e13ac6ee437586fe0dd46d6837b18bd06be0d78bac924b17946ee492385ca3802490c4211e25246e275830e922f10ac1ab4913894e3a2a487c15320a92436103890b89ee15e46f049079c3e34c227cc4f90e8d241633185d30cc9240606480c7004a24e476d40418b8606f402081b6907b08a47e8482d905a20f2369c6d304560a22425c4eb0cfa212c70b48ff85d23b0a22ac34106860f7c1e9845509c509461288f3c91cf003400481168eeb0b743ba873a900f201c67741678c1a059c6fc426f85a609ba32ac2a911cd)) (q (ReplayFast.packedGroup 6 0xc0417491230a5a3fa47de868d0d320dbc06a85471d7a40dc1178ec9180514b61748fe9183214b4346889e926b4084225900f113f035436a90aa8fe72b1449a8a8d128a2b2c72a8a3e8f5f10fc44f44d39c760f460d8853a83c30b5421584e90156179c4a3905f09a60f443f987710f5e07824a3c2d5102620743d4877103c3078415e914483c302ac2f381e0926b2b0c4858935114625145468ac515562b2c27488a8928b033c48549438c1217dc03149419066131c6aa44bb854e053c11184bb211524f616988be92730a9c0a78223127e12ee21284bb1652071c07b8024926b24d456147038d721c0c85090b8926b2b144cd8a8d11b6295a207c5030186188c207453d85a614f23abd0610c660c042e190910eae1b3c11b493388421f5a498c5291e110d6627585191c3a3a020d3c1a706b106766518c97033a32a23e3c5c30e511b2e2858dfc896b0b9405d905d059e12d40fb4523829e37520b6c6cb0f8e148a0a6c14d02d9148e0a6852291f737344be486585ae13c42f18f8110ca186c175875a8ea70edc1fb40b985fe181416f81c50ea63cdc86e80b911f5242e4858ac2876b0cbc26183b49257181405d8b1e9217266c56484eb151a0b5c4858ac5123a295c20c904d1e262b2a48ec4eb121b1e6c6d5490b85ae10ac46d8a570a061c2c25c8e2b147e2aac480c5df212523f60e282e505fe1d4c86e905311f7068c5878afe91eb1f7c170822305523e7c08888f30a7e23b61d081b091c7419c40d82a7101d238605d90fa91b7188c15c48d584421ada3fcd0230ff225f21bdc2dd06f5233e19784c91f5d232686e896c840b246c06188110f620812416c2db097113fe20c84fe8d133b74416868884e309c439c4735a1fa109433b81191df61cd2461c2370d610c56314840d1eed08f633b85df047a0c547df48bf85e2373c7d048af8c120352073c0e7115d22ee17882d517f1005e27581a9002e314a45bcf6d1c3a076245ac2ef1cf922be0398116915b10343148d889153105c30f8d888e17105c1ab41d78f9a204442b830903ae1c2c0fc48a3838a2bf244fc0f907c919263248ca086b7164c1ad48898b6e19921adce2d06b601c471d48878db219bc26e88871d7e3af4317862b027a1cfc0314887845640aa3aacc21208a0b8c34e84d909ae17ec2f7837d049a0b2433a87550c5e04f243fc6db0da2018a439c1cb0a751bfe1b78ed28c23110473a45e58c560b0a272d0b9087614444868e3a874f1bac47a43298dfe1ce218ac0a501de300a0a6c14d11910c4e2e382ae8623143c0b88130823f37cc08f414d86520c541d3887f10e6236c2f286110a0a22fc27384b1116a0534467842b09c9053618883130c020534026834d1b0521fe4708315019e236a2f2c5e5117d213e05980b700490e9e1d383151fda236a1d3c31511b62354194831510fe232c42784a5114622bc17883a70a0a1d3c7b286b9104222a243fc8d5095a230a427c8db11aa12dc25688b51186232c45788fb11c2238c46784f7115e143421d84e311120c343e687d51c461fec43f8337077a213c45d487f9c7602fc45b433789ee044c0b880f3066d213e2748dca8eeb38ec4138071013e0e840654611917e12cc46a45e5894e230a18bc5e50ee90c5643984eb062e0c542818f29061d14261a7882689cb0c5c18a8f290a310ca627288c9065213ac476437989ee10ec48043298a12230c46d84e51192141442780ef115e21fc4438379117e0ba41888329227a3ecc30884131299222620c8872910f221c465851b103a1dc44518e4b1159221e28d80ef10261ffc45f8311062e139c228487f91761414274889e909f1394464884f110e250c43f842b0a3620447118888910f300c27e88c909ca143c443843b1163138c445c09b1f79221e2828317062a222c795484f89ca232445888af0c02213c46588fd09d2258448e82d31c9642043e68dd91e4a3d9435c892b110e143c08a84271d9612f44a348fd89ca2324476c505113d213e282884e9117139c44548b18a0a3fb4300884f909e227a445c88b1162417447e82d505e20c2c3ea88938ff6224a1bcc311062e139c1bc8980919710ec27b890b0d521cf40808bed1d2211c2272c8c91196139c45f88cb09d2139445d48e39f7a3fa42f7808d11a318bc47644e591c610ec46584e511a2236c1748a1b0d4a238428684e3125b0ef4494c3bb124f160c491c50d08760c0c0b890b90262243639b84a3097a3d52485c4fd08761aa40808901897a11b247dc2a11145238e28488c291bb0c0c3758b3e91a3234446448d98c360ae2468c4eb11970c5c18a85031e55231e089858f040e0ef432a48c58886043c07b8eae918310ec34d8e77097e309245bc313062a22ce28184049163213c4b284ed12b5213e27384e912a91426464884f09ce13ac45f88db0a1222b67f688d48a13232442784eb11b61bec23a80cf11c21424457484f9192140444f4611882e213a2b2c4eb0c22385a194c46308ce3632026c2e909fa0ca4601804d1e3a0d142b288fe914b1c8c3a1489f862e0c54795484f8a160c4c18a884e9137149c1e045098a12235219bc3372011201608a86eb0e6d142617888c3062e0c4c28486bd100a3e3244bc223215109c633b873b0bbe09c2448c67b1d4122262858313062a187c61848858a3a018a427c1dd0c3e3de2413c50f1f11) (ReplayFast.packedGroup 6 0x2d32336c43b0cda127435c8f250d8b21b43fd876f12d91546000843b0a1e0b942a88693897e39dc24e86090bee21fa2a8c0010a1e03b409882ff05d62f7c2828fe90d26154420c8519102237643a786b90fce1cdc5a58b3d094a3ffa2a8c43b0d1a19b42a8849c8cdb14142528517103a1dc43f38a5d1932292a076c12b000210ec282850f0ba203b430b882709461a3425286b912a2145c6208813169a376c70b84bf1695185e27b843b00e2032c04f84e281db3d7c27b843b0a1e0b940e280c9018e0e840798e53024603b411484e3107a026c293852f0c2e12fc32a8827093a11ac1ed86b9070621d44ae84191b5e2a2454885e31529185e27b843b09c603cc378866d09460de441b45d1800213dc21d850f09c6027c1e085f71f790006000813389ce13a4554402f8226043c2a1857a801b02d40b84001805e000437d847502660bfc0e2800d022a044c092857b013a30f22bdc10f05ca05c408280b10246136c051400d88ea000437d802f02660bfc18788111bb2143c09886c5001a02d40b6c1c505ca1fa46ff81ef024607ac26c816d0dbe43d20b6c4a311d6127204ec1c5013904ce187881d0ee2204c6ed88111bb21414099896f05e23c9430b89670ea215ec13282d70e7607e46d5854f0ba2199c484816c8d8b04ac28283a111361b12499caed14e91b160e289330d721b7c36d86c50e9524ce221850f11ee128c475c4c1107d226e09583a108861414287864b113624cc41f84c111d61272499c4a311d71ae43a782f514e9226e221850f0d1a3c9441f86b9126520fe71c8f551c211a362518a25093500be8328431113625a47f4800120ca00bc287889b02620bfc1658431009a13f4172868d0d32165447585f7016a026c43f806309c6110c1048351093e130438f808f107e04fa44dc0011fd2049409582e51136002c00480b501962514601489ba0ca13f47de844b0bee1b6c41e863f1ed60824038806f093e1c7c2cc483d8a1e031c44d83a0805f000441e9065086200bc4b4850f02620bfc09f483d805e4194218883d12d3043c0898961841202d445e8b58907b4194218804d09fa143c09882ff0c7e112c36d85b1107a20fc45e8209011224ce26088f6917b02d4458c03f180520fe1788375107e0d344d8851f1b1120fe24f83af094a147c629483d86a205fc2cc4209820a00940588c02805f04ac0178f6b1f7a08244a383eb9c320412104c5f709fa143c60180b110f60fac0f480cb09c63eb40378065088208bc15581b4805f04ac27e850f05ca07144a2809d18060e8422188b0800300044b0883f005e2f7c17d811512d220446ec850505ca106409f81c51cbe082422f8933023202d441e88bc84130ad4104828a9267060c6ff8237129900be4b488111bb220fc17d8bdf022a18642828419005e04ca41fc615056224cc4c08982826713fc41f402f83260b940e2809d0742394c01786b90e96186c75c81331c2100be221850f11ee128c265838b07260e441c2835d18be361c6658db31b6a36b402a802e92c30004116813e800300042a48a268c2f185c4b04675888219d2513c96f12c128962528a0f8d722dd22a4cfe91e6613f428785490037006c44dc4431eb915267f484fd0a1e3ef430485f70d6619ac1e0809b001604146014001845a00041ff879b0619000630c81c5013a10640c981c505fe14142878d890a32186c4088e311d72376471180bf024a0ac479286b90af62bfc22188f70946132c1a3835d07160e4c1c28391080a361c62f8db31b5a1bf41dc8001005f00bc2a4409d85ca0272116c1c505fe143c27e8fe9141e3eb47a7822d0036110c359889b09c5284627f8b60913f02c444f4a0f85ca071417c8e5f1fd23ef430486b2941b2b742598ac0940b08a47d649658d1e2b7c55a8a73158210844b2483f8d1e2d3459c8b47107e2d124fcc5370a5e1bc24eec4ff14b922063478abf1506220456d49d385ae13ac1788505164225b24c3cb7f16f630745b7493385622dfc30c893293072f9c3478fff174526061188733130a18644998bd492ff2d043478adf0a06106429c497b94c22b0454290e715bd2586533896114e125ce16b8f1292e313fc52a4921903a1dc427f8ca114bd185e347897112422acc30b8a7892df1a3c4b74971924213fc5ab496f924225b63f38a5292430b4c49049698ede2a224b3cb3b115a2e424b2cb510a31258616b8920907f3e9470e883e92bb3c943a2c74510d9185e14986810c2d1ade14e86b692b7281420f8a1092b328245068a0b13a600ec4ef47ef94261fbc4f2495793aa1fbc4e649558a860b3a3ebc40d0fae25f2207c4210a06103c3fa8fc2862b27144fa831513d525465bc87f9167124ce4998ba512a22e0a499c50512662e6c5ce8b6f1746108457549338a0a25447b28b7912662dea4a8c67f21dd22ae2828c4b13be278c4e189e113ba12cc455841f160525362188d4a929305e40dc4947802a00240824945838a1fa40718fac926b0f54218436f89fa0dba3f9c53f2182071c7d6473f83461982073c0e704251b563f98ac28d9f0b9c3018b8d20421a3443a42c38c660b0c5d484d720721b543678945027a1cfa3f9c90b126a18043f94945849a42aa49ac947126a2a344cd894505e220743b89145147d251e3f99065121525163b78aaa926b242c0678aca913f02d4012436f926a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec21e7c5af0b76018a02bc00100ae0f3c2a4444b838a0b9416743cf8b02112c02b850f087613dc7af84bd09c60f3c08c80b1078214dc29386af10b50f3e21d850f09ee112c25e84e3185610bc7af858100020b94644812301f211846c38589022a2f7c0c38617013e365c07983c100ca175462f8daf06ca0f3c5f84589894a12f4615851b103a1dc428782b10b12061c54b859796822b7464c8a728b13143c092848d091e1c222c0c44b00ae000425f85488897015c000854900ae112c000843b09ee160439b858902323c7c23545898002112c2c088270e6e164c7af84f70876143c172812301f2061c30b8bdf0de2306c294846906820e2443a45819ebe13dc21d850f05ca04540878113024e04940b884850562150c0588499059e08bc7a7853108d238fc1c383890dfa04344058bc08aa3143c012818712fe2f7c0388eea830f0bfc0c3444b8002015c22585498a062592225c0570002143c21d84f71ebe0dd436d844b090a209c2a485890aa20464235846d0ad20e1c2c082072022196a2c4cf5f09ee10c42a8811908d611b41c38207202210646d88daf1b5a191c56c455185ca07d22a4c50f0596071430b8130890b0b940878113024e0a044aa444b887614d477a43758876405c7af850f05ca3b2c47b84990226049c2a18f511135015e1ba80570a9108b628d878901b9015e1ba804d00ae08b427e800105ca11d437d90651f7a22942608431136218242fb887f1fd2332c6c38db51ae21c7c1358dad0d92211c3d2877b1c6e18746888c5f00d222f4044437580ae13f428782e50876138c7f484631116048a116c4fd05ca04540878113024e12142a8820900160f0429b822f1df1015e27e800105ca2d547de84310bee015c1ba844b045a283433584211b51112e39b88270b2606ca1bac4fd16aa10c4087867512c1015e7de85f70c1213f45aa82e50df634a4225887f009a23dc4b0849f06a20d342cb8589041226c445e8c5f1a22361c6d6837500ad2586089812512c1224e27e82e51f5a07dc11785f708823d7233ac1270226043c08a85519ebe150c2a8466b97a2303446d8b5a82e7358c62783651ac90006000905d05ca1f4444981730cd619d4095896987d607144b4496d838a04ac82e82e512d339044a8c1c512d119d630c80bb0a1e04c416482cb05d60bfc48487450d7219d44b684a50996314c30d88ef12d2110c251838b069a0e144a883f492db23dc4b447458a0a1d143a74969a0ba0b943f4466b82e6000482e88930fa202ec27d850f05ca19ac260896712d204ac1f581c5059e038c0b6496989821294287813105d60bfc4848b9f18a61ae447584a292cf13842218e591fce0fcc302843291d7251c7558e3f1c86149475d903d08660dd428f466b82e6000482e88930fa202ec287866b02560fac0e2816d0d6b41741728e4087d7251c7b583ea8cd741744a3850f17be04c41659095092b182c2fc887f093a127c22084938d6a226a0b9c89300021f4482e80bb0a1e04540878125020a396401f8173094a123c24a86190562132c086849308160e8c28d86fd1026202c6ed8b7317663e945df44938926417224ac50f00021f444498115024a417408781051cb2012c0b984c1092a15be4708432892b41740828493807e02ec5ac4173a0ba012c01f89470176124c30c82b1021a12541ff809d0ade05cc03f83b10b6638d40da456f9c4e06d224ac615130e36f411a8cf0892741744a380bb09f60b9424986b9092e125436886db02e619b4031860b006a07dc1d8856f038a1c5c71a8b43121225d40d789bf173d124e05d84fb0926126477490771fce0fcc302860b0bf210cc8718062892741744a384fb092619b444d866b1c7e14c429286b48cd702ec27d834d11d60fe433589518c16018a475c0bb11d607ca484c4eb09ce2842475c3d516b1226e39587271ba60aba449c0010fa2417405d84fb0a1e10ec7af80f901da116c25284bf08c6138c1de80f30d8a1ae444982eb05e20bdc09883a116962d3459c85a18cfa1682449c5050e9e224c43646c58a1e13ec33684a306a201c409882c9059619d4031860b2129116e28784fb087619b405d8f5f20ba03e407687d105ca1cdc41385930ba2116c7598c1b0c1615ac5ef83a11ecd116e2c9843b0a1e3ecc8818e3f1ec2116c1e9807117be0ac4086807f084e1a4e62f8ca5019a3222336d01111dd174621d820710fe0ce488140ed822604940b885430f45024628788f7093a39647f3408d9bf2417427d850f08763d7c23184e3077a0eec0b880f3011a0d444134001812213a42758ab30cda024427484eb1566000421d850f05ca1a4c28785d102622f7c00084f70876138c04884e905ca3fa40768c1b0a5e164c1e0882701622e3a076c2ff05d61cdc25284bd1532146c40e87711512277464c8a66812300047af84f70a1e0b940768115021e044c093812502e2150c0588091059e08bc7a785310d891c2621d84990e1212f461547098876126425e8e9508c210bc0868c5f1b0e365c1b2807e8d8b10ec362849908d238fc384887587062d62362c4bd1d2a10bc5ac466d821e04540008f5f0226150c093855185ca0b3c7a78fe881db143c076813105fe0bac000843b0a0a154425f849d0d721b143a745518aa2000428780ed02620bfc17585050cda10644a885191026376c3f38b4b1c2e) (ReplayFast.packedGroup 6 0x78c2ee41e784c209643908717055a127c89b834f00d6333c2178c2b137e36a202fcfcd0d3a3e1c30485f7128607b443f835104be229424f402d843a112c00088c50a1e017c016821f03cd0e0e574851a843f300c47e8187013a37b40ad838f03e5079e225805f005a300c20c82e50246136410e8001118a143c1c184a50996146c40888150f7a1dac200812b086a10c41c583a50746128c35c8453029e087c0e481e70a42197210fd08b059e19ac4bf821f17d22e945a786b70b49114e35c8b0d05ca300c34781ef059a10942a18261052201bc33b8e0d199e1c3c25d85a512ba2c4a21ac4191a9510065ef86748707143c24d849d068e1ae409f80bf00e2187406581c7211504fe5ef8400805b112c02f802d0a1e087400088c501fa061c08e80ef05ca04fc09583830d26129420c851b10261ffc34782cd0392071c2a183c100de138c21b8483051e19ac4bf8bd917d22fac33d8452870704ac0778fe90a121e741c184310c0607ca1c1c0bf1a961d7c0698e28827f143c10e8001118a03f40c3805f08960b945ef8131059604fc335897f03de2f645f48beb169e095c33d80c3195500b6287821d0002231407e818700be112c1728435025600b420c8647086210bc1c186c9093611043498709859a150c03283b10b5616dc16846c981fa0b94038834d0a864374602823703ed0e0e21784310d1e0d1478e8e6f07320e0c1cd85530bfe43f424f91171daa1ae466785a512ba28c2323c68f0a1e061c6d48615141a0bc4323874521161ae42a18071093d147e30a8a0d11521f9c5af84b316d900b60268fe90a1209243ce86950d4e094c038806500de0b4424f8587076206ec02d8867085e30ac62e8da106c2359c677802d1a1d10d6287821d0002231407e818700be112c5ef813f080319ac200413f8a1e087409882cb0002231422582e51fd21e740f7405f8b2e017a078c187013a056c047805081bf18fc28f8db0809f0b947f9804e80bf0b9409f812309b20004225821d224623142878475202e126c24e86b9086a02fc1a382310c3a23f40c3809d0862009c70f84191a2232f4665805f01be03c230ec68f0b7625fc20c8bd1061e0ee43fa88b28b7718743a2453585ca092c0f744358a1e0b9409184d9093a1ae426d868f118a04c416482cb05d6028c21a87450aa110d6172815b16521c5c130413f8896000410e88c50a1e047407e8435098239c409f812b085e30ac6658d870d920b340e481c70a860f04038806500de138c6cb8c5f1a22120c1b28db5051e09b453b413f886a12942608001043a112c891850f17be231407e81870b761a3c09f8c2b1242146a21ac50f043a000446280fd030e112c891868f1f9a10d4095853500e20194037849f1dd61ae436d8709059a0b440ae8ec1006a333c15685a512ba25fa384c001086a04ac364c2e50d2514d600088c501fa10d409582e50d5d10d600080fd043a143c09882cb05ca231436286c90aae112c1a282eb22461a3c7e685350aa21414187874510221ae46ec849f0ea20d441a7806b0c36393421a82370bb915462a88a968a6b143c09882eb09c214d424d834f00d610d229ac68f0a1e13840f1849b0d7214d41a7842f0e8a15445e88d4d07011b2605181e3077e21fa362c2cb02ba07ba10ec44b0002231417281150226049c092800d043a1b2426585090d8a048c26d853702b61c243a7815b05ca071447e809d071e07da3a7c66b12fe10645a780c319491c261d2839700a11b2610e8597898210bc6158d4a89631fcc601438f9d460acc12f421d85ca00343648123000223140898127024a14242588115089608741c7840192fe28342cb8b4e871f1a3c282830f0c8e204420c86150b5e37646468ca71b521d4420080cd085e366c1c78c628d930004362c8c50226049c00682e501fa1abe2a18693a1820b3a33ac5bb0cd71a3c09f864793a6220230ec2f10b5d12c61728001001a23140898127024a1424297812309b614dc08a844b0a1e087425885bb92fe2a5a2cbc0c3194d0876462800d09b614dc0ad84d9022a143c17281c511fa02740fb890716560872258c68f061e20446ec8505096210642d7874f0d72165c2178d4d1b5116be17b8c608b2f0b9409184d90b021262258c68f061e20446ec850505ca048c26c82f112e23e9c3a886b90932389c2c0842f18563d1c6528d111b5217840ff84b116a516067e6834d0b021a8403181c920a516060ad82e504c20b348294537822605c42a180a28a5f3f344628113001a045417280fd0a7e150c05183bf04820b3c81b852f10fe00d4398452f9dd21cb41e78e428a13300c07e8fe90a8609247d6400d81620032225c001118a143c21d84f71ebe025c0808f9517da02c40b88025030e015c25e844b09c5116e27584e91565112e2bb842f18560f046d88ccb0a6e14bc378900b1b6a01c471c8ca51a2207fc1368a4c80af10ec2848aa68003000422d80570fa22a5c82e858105fe2544071844a8b030fac5ef858088c72a141498a7288b7015c82e80bb09f60004287843b1ebe023407c866d08b603b434284a5097e12f4231818709c60ef407986c50832146c409881d1bb61dc42d7859717be1bb437280651c9a182c7f7830d052213341ff45af97062fa47e98bea8b130abc398458192f629ca2a0c4d90886150221ac43513621a4a2a4ce59007e)) (q (ReplayFast.packedGroup 6 0x5ec1d988091366102c4dc89a70ffa0d7a014d05d01ee1f7c2878125030e04ac05d84fb05ca00a403b80d30a7e21341de86050115034e000812b024a00a403b8fcd20ba03dc3ef850f030e019403781e901a604fe4dc89a7135a26bc3fe862908263622069cccf035e1c9438d849e80ef3f34260849f0db60872014d05d01ee1f7c05d82e5045a143c092812b218602fc172806500de05fc01481e70882437425186e51c1a0acc87e40298a1e430c0bf905d01760b9401490dd03ee0e6430585f90b663932014c1930a1e430c0bf835d01760b3440d81f30b7e16cc168844109360f641d18028805b33bc62f87951b0d00a60298d4b0ebe31fc67280291a69000617284750a1e0004462802d0176417486187df01da061c09f80d302620b2c3d1853f033a062c035835100ee0d3c26581ef04ae053c0ae824f0b9e04340d389bf028a318c68982691b79069e0d38878828b26fc0a2419d8c1a37e43ce81f6831700b482e80010176034c28788c50fbe03b409882cb0f4614fc5ef813f030e430c17283b1029e062c265808f226e01e20c5c02d20ba000417280bb218623143ef80ed0a1e061c09f80d302620b2c3d1853f0762093c0ae814f04ae2f7c0c59029212a18fc1a585df0bf239341f9806907521ae42c38145033a0fb41d28d548753127c1d4859887e701e45ac8fd50b96102c37e851b1026376c1f98c1318d6311a1f9c7fd0b4a429c588418b8a621104308818b09361ae403c84a5074a0ea40a2819d07db43446a543b18a1e04c416581ee81a7000401687df118a143c172812b01a6094603882510a864372069c001118a00b43ef812b0176417417280d30d5d0e6612081ba81a700b43e8806f00ca0004462802d0fbe04ac09f850f017603b40c390c320ba13ec17280d304ae053c0ae8245049e07ac77c87a107320e6e265856d1fce126a1ccc25b1c9a0e3c24f86b91c0e161c0bd88090ffa147c0a2438f894a43c427084a30d72161c404814484b71104308849b0d7212940a28809073a0e3a0a2c7fd0b4a2dd451840d3805a02fc28780bb09f6051422084e303e6181449a8d4b0ebe034c63f41458a1e00b400090c30fbe02ec46280ed027e014c032806f02fe0d74009812b030e13ec11881d108ea079c0c9887d04b6127c3788e070ae2161c0bd814506972834484851e828b366c6788c8d069600cc74c814484b7096c37885871035096e25184e121e2181430585f90c7e39342d9859883cf02ec12d849f0936079c200860b06623f9a12dc06f2186417405d84fb05ca096c241866d03ce1bb43d08e4d04a6182c198907b071f0e8c1fa41e7a1860b9470682b303cd096e25184e121e2182c35690c1205e096a0bfd05d017613ec265817f093504fe287802d0176000446287df01da430c82e84fb05ca3f3409f813105961b143d1853f071e0d3c1a883431c9a17e41dd83f8871f00b482e8001017604fc28788c50fbe03b409882cb0f4614fc17281870d8a2f7c27d836183de095c0a7824f06c2130424f849b226e21fc27080790bf20fdc1cd83f886c3023c03c8fd50316162c394413f800200b47e688c50a1e04ac128813e857f1a746fc42518fbe417405d84fb05ca01c429f8543077a30140fb86050c1617e4031834d011710cc045413f8002231401687df0256143c05d80ed03ca04fa116c54303dd0796861905d01760b940ae824503d63be443f849f09461304834413f8002231401687df02563f3428780bb01da079424f849b0db6138409f821d80be0b9477c82d1079e1a841f6413fa0ba02ec27d813e83d301bc0328013055a0afc0dd863f0b7a16c44778f0083cb1304000802d05ca079438a871d03cf017c12d41e58a1e00b405d8001118a1f7c076905d09f6128c0bfc4e1027f15bc045c3f31f360fda02fd05d01764302016c4190896017c0f3850f043a0004462802d016a061c0f2813f1fd21a9c34a8bdf0162009408c80a50116053c128913702fe0d3c0358351085e173c40486f11ade2774518417fa26e127c03c86b900f608b450684ff19ce16ea045cfe90d2a0134287813105960b940458351071d022e287813105921a541658bdf02fe10bc6ea86030116037a0f2c1e700be0004462802d016202d4012850f043a112c05f812b00e20194037849f093611040f4804d1fd21a9c20086f10b0e0ec42178c2b0de2161c1b083b1073207940a7880914410e663788587014a06e41cc440184461bb416843998de23fec159858700b60ec44df41e98a1e08740f38001118a00b405880b5004a01c424d8441093e04ac05f805f030e029422582e50832191c218842f0802231405880b5004a01c4172908b0dda07240f487090c860e6432e4401883219ac5068ffa83cf017c00088c5005a02c405a80250a1e08740c3811908960b94265834f03ce2f7c09882c9059610047f4869502fe053c8198fbc82ff0964159808300f205fc1c7c9431ba9079e01680bf094a029420c8ffa80bf165c22582e50002087401681210232231405880b5004a017c347850f030e079c038849f1dd610d20f3c44b05ca000410e802d0242046446280b1016a009402f868f0a1e061c5ef81310592079c0a7815d20660e3c1a7849f086b1ae42dd8550871f143c0c38bdf226e04c417582cb0d1e3f340128c2b011e01e41a88e4d0aa216ec42986b90c36) (ReplayFast.packedGroup 6 0x1a344c940c593ae02be50989d5130a2822045c013097a022c172811d024a143c06281c5015e37fc2f9801b0fd102be2878001134a004c62582e5015e1a3422187e8818b022c25e83ea815f27d44f789f3139e27ac282882c812b207c405408b8002004c25e8c4b094a0b94045812309b2135c09288c50946087c048c6b90051022e07b80fd0002004c25e8c4b094a0b94092850f02560e8401486b9094611043578c4b00521ae407e806500de00fc4d2802d011614942d583450b320ebc30d840b18a636242d7408b85ca08dc88b82b300a63be41688c290315014e1669070807f088c147402d989600a44d288ab0d7e0bd42508c52805326945ba8c411389004e3e88012802b182c2fc80628027005482e80bb09f60004172850f17be004c016802908763d7c07c866d01da061c09882c905961e8c0798351069e00fc25f80e2807f190c71382b116d200fc6668ca71a2635cc6dd81ff04ce270a01fc48b1dda20ec031860b03e900a60168013002a2f7c05d800100a600fc014905d128e38fc29885250db6124a014c001007e325405d8015002600b44d280290a1e4174246813105d60bfc4758c52807f000405d801517be004c016805320ba251c172834d0982022c07080ed092e00fc025889b0122393c71a409181221cbc0d785c71311024639081b9055d022e260834d20ba251c5ef850f017613ec17281310596125404881f709221b443368063079e15ac0a9858880a72694014861912b20ac40bf82f100ba01fc02984ca80ff0ac430c8dbd1ae6275c40589e280bb12cc4d04053894a122c1c583850722314c1fa86fd0c0a1282016c013002a2f7c287905d017613ec00082e521861f7c07b80ed030e04c471382cb05d61e8c29f8351069e00b47e686c50686018c2fc8fe70cd900b664a8029134a132c6538b9f18a6344c36e81ff1385004e82e80bb011604fc82e802d002a2f7c2878013011641dc4178053017613ec00082e5005232544d2805d01c203b409385131cb2012c16781c500fd022e00a8013005a014c82e80bb09f6000417284a5097e251c0148eab134a017407080ed0d9a012c727807f91c2037a02ec50f02620bac5cf86b912ce128a029d05d0176130409f905d17be143c2609077105e02ec172805d01c203b4093805280bb41744a384c117be143c05d82e502f6126c19984951fcd00b6009801517be143c82e80bb09f60b943ef80f701da061c09882cb0d8a1e8c1b0853e802700545ef80bb078600040e8802d056205fc0698b69002632346b98ca71b360254057807f08c601743be8781018a104c83940138a1e417405d808b00260024188903d08660dc46a540d3a0ba02ec0698135027f3d7c07c80ed104d04d6069801500022f7c016817f20ba03bc05d82e5005226944ac8505026a03840768e59007e0eb4205842d1b121fbc4ab87bb094104d6287868d02f6127c2208443181e1522069c01500022f7c016817f20ba03bc25284bd005226944ac82f118a6415c30d881d0ee218a406981271c6204164e08e4b1391034e28781310d1a0bfc21b89c10afa272a016c01520ba02ec00082e521861f7c07b80ed076200a44d2905d0176005428780f70fbe03b409882cb218600040168615115240a44cf402d802a417412782570176143c07b87df01da04c416582eb17be00045cf8c530d7240a484a84a10bbe1bf47ff859b13b619344f0402989d6139c50540158fa200a400a802d020a01c409a850f20ba049405d84fb01a61b6c7658967093904d60148015005a0414095905d097e20fc1f5410580e204941a684c101a704ac82e80e307d6034c0e2804b0d6a0412071c50f09f610ec1ba866d0ba1034e095850f20ba02ec17283eb038a07dc30585f9092a397c031402d802a00a4038905d024a143c016808b01a638fc2c98736805b143c038905d05ca00b40698f5f01f23ecc39b81871d6619a430581351099034e069905c805b04ac82e82e5097a25a200ac02d20ba049401480bb09f60b94287812b002a012c0bd8145027e15b4082854101c619b425181eb059e1b6c38c8fef038a062e321865c828b0b9405d802920ba049400a804b02f6143c01684fb00020514045417b8a1e209c2a0849a828b143c80586b916d2019406489470876209c336846101be18141fa840b0a36204440e8dd90ee205ec0c583630ac205120c5c2b102e605fc792846282ff27d44f989f113b600ec4e7417b93d227444ff8e4b13f5051637686e51c99037e1b884331b2e317c6c3836501bd0056016905d024a00a405d84fb05ca005409f83eb027e143c0e281f712ce182c2fc887f094504fe25f8826802b143c016905d024a00a400a808b104e034e4b683ea8117132c22c806d877a03ca016d05d024a00a4172812b005a038c16781c51ed5014e77c83cf0a9100b682e808b1ebe25445864015805241740008015001201b4032806f005a032404582b5035e04fa016c02920ba00040e8819301a62384032806d00a6002400a8105005a1184413402d86e210cc6cb8c5f1b0e0d9401640d380da002400a905d0117041425e88268053143c09580770fa200a203bd05d01ee1f7c17282508053417407b87df0a1e04940c3812b218602ec27d800105ca00a412b814f02ba09141278c0503d60794626889d0a8601941cd825b05a20e3c24f8e070b0e))) (q (q (ReplayFast.packedGroup 6 0xa4446e80af01162a545498a75053a287c0a787351ba902be14884311d1a3d5c6d4848f1c761ed449940a38052106428d88150ed620443de8e230f62000402d88fd01462a545448a8b149e140c061867b082242f438740a3811623f4462850d179e2d2c28180c30822186c60490b9101e2e8435c81fd10822bdc88b886f113e1574033881a81170c0c2f985ff0c75016e00083030a1a0b942188e8d1eae3a1c6d48d710dce120c159818f066a053c80c8e4f1da500a646280010606143417284fb017641743ef80ed1c76061c05f8077002618140299117059e3be40e0854300ce01bc027858302ba022c375802905660c3c614805b0ff9022e1488c291172287a027c4a3093e402c27090f0805320543b588131bb620443d88a9515262a2c5278a1f1eda106433d82b707061c440cf820080270c0c7468f571d0e1b843739031002a072425a40018002269400080130052013c832806509d2265a032c8a9133d013e00089928077227c601402980022694027803b0052004c00082e50a1e019421d84f71ebe12fc80b84e301460f6c35c80f90e6e126408981270a8638fc1678531045d019600089a300ca013c01d80290002004c55182e505ae031404586df17be405c08a8eeb11ee325426c80710352227c2ef854103e6012c091408b8002004c551804f00ca00ec16b82f10a0a3254438808b015d031616b82f10a0a0b942528b75035221c435c85df0522022c0578bdf022a42a4145806f059a08a444f81f4815f277c4c289cc81170a4c4c740658002013c2828013154627ac01d89e9083a14644098ddb00ca10ec01484bf09ee27cc4e782db0e7219dc236873b0bbe0b9480b81191bfe02ba027c001134a00ec00980291f2a013c00080cb018a034c217808a81a7031400080130052032c069408b954632540458a0b140e27f4191841d1b09034e55184a51346022e82b881d0ee2204c6ed82f105ae449c85383090cee177c820808a818b00a401d80131f2a013c00089ed13d227ac191841d0189032e1548896818b10bc6c3403b80022694014803b1f2a10ec26080010026405c05186b906e902be4f585af138a10343cf40a38a0a2a8c0518f2510da1fec0488518814714144f589db05ea411c5e4403b800200ec4d24091881a265a028c26b132100ee287802909820b9401d80510dbe2f7c17d9017022a23dc7758071113e15040b68b0c80a300ec000899305e2268c01484c100a20b5c04887cf1bb607e433b872706261caa048c30905221cbc2e38989053e263a028c00113260bc42828091134500ee00089a3132600a401d80a300a100ee00089a3132600a401d80a385e21414048c6b91fad022e4c88299131101964f689f31f4a273a028c4c100a2049c2608051001a23dc28782e50a5e048c26c84db0932160429b405191ee143c1728131093e078c04582cb069e227c09180a30a7d00ee46284c105ca04ac092849f011601c444f812301fa150c29a82cf04921caa014c03b005200040098bdf16d22a8c028403b80ca12f4014800100262a8c5ef805702fe00ec4ec8a17142a279c33e868a807726844c789a30076264202bc4f7118a04045f6800d00ae227a032c0290002004c032408b89b23ce2032caa317be0174028c9a50a0a145c40e877113423ffc4ed870713c900a60328071002600a421d84f70a1e00b4271809f106d00b62878071024a3d7c27b84bd0c2e3b2c063818701e623148048eb106f100a6000805d005a132c04580010026017401684cb024a143c032807105ca2314027889f1b1a3234014800b01fa03c4065402995460174265812500e20e842a1842f1c7200a48458da90dba3aa2016c00100ba0144016808b8c3226940628dbc805b004c09280650a1e01c4462889f005a03f410f8b0c805b0194038800100262a8c02e88c5113e0144092812b0a1e0b941d085430052422c35c802d093a1b247cc4051800201740288619134a02bc4eb8d5e80a3019403888c5113e04ac0328393070a022c0ad80fd00a1022e000801315460174462806507160e44246834d0a1e01c417281870a86437484589a5005a038411b8b410cb6186c629406580ca004c00082e5024a209c04580e280cb1294032800100262a8c265843b0122034c082800d0d72143c2514105820a2dd44f989f10b42273a082c9f5142e28542af89d881a713dc21d801305ca143c271809f078207242ea81f4812313dc21d810117da02c4006850f012e128c27189f910f5019604880650026000406980e39896017430c89a500fe36f408a89d7093e283c4f8409180ca004c00082e50117022c04880d3824a209a048c0b500260004625805d001a127c46283a10121017602e899881172fb4625850f024a231424d849f09b21ae409180fd074200a430a8a0d00ba271c4568a0080cb004c00084bd011602d400680650232129462589a50a0a145c40e87710a1e034c25184430742038417881050c52314a070c50513da27c44f587d71389034e4d284a50d72120c0148b75074239940bf40658002022c0588119016a004c25e8c4b094a02fc287812b024a23141d080250052019403786b9094600fc22089a5005a034c1788c530c36037c15980e103da17fc88740e18cc20e8c32e40df8b8a206a069c5af0629022e0008013097a312c172808b0246136426b8125134a) (ReplayFast.packedGroup 6 0x379a017c6e1005e08bc77c8582807703841f5403388620054005805d0075006e42589b6801b002c0008033002a0174172810f001a044c045801b03ea07cc02585428037022c08a800d021e419400d84db024a14dc037804f022a01fa037c15b222e2122019c0010066013e2478f568067013c0898115001a043c00083030016005402e82e503a201bc07e853f0a86024c12082cf180a09246468d7319e236f401980ad0efe050a037c2b100b635ca027c00b002a0174000905d08623d5c247803b812236a2017c5250a52149c1178e9280572dc425f86d70a1a10ec24c807509ee138c7af82e51a52006c07c80f30a86227c1de809f02423bd40fa401b85ca0034091400b8016005610d80008017000400a83030016023428684fd0876138c4658f5f20ca0b942188419005e1294402805b0562006c058800d02320cd404d892306221dd4413846b07b632dc35c8f6b07120e1c0fd8c491ad635a45488a7f14da00ac137401b900a0c0c046850d09fa10ec27188cb1ebe0b946018c8101f2006c3ba8311193e12140e380cd09323eb4624903722ae0e24234402f80020054832800b011a106421883031ebe028c046850d09fa10ec27188cb1ebe0b94601801b17be016c1588c811ace327c25e80cd22ae312200dc3030a1a049404f809509ca0f046048fcb1df1002e0008303002a013c09384fd0a1a00bc0e288a30036002a017c03b083218542528001002a013c0378e3b17be0034017805b056222f4086406f817e0fac58681251ed6300c10480a500e2036424f87850dd61f4c071403b80020c0c00a804f024e13f428680b50832006c03781c5001700ec71d8bdf0af600340058c030096224a01dc0c901c200ea093c5f71e6623fa070c30305ca2512037c51b103a1dc40008015009e02d483280e1061a0a4402d89770dd62f7c08a828b04522c340378208816b419405d905d114637e41f58ffd1e6638ec5ef863d005e016c15890b9117a123c1fd404f8002005407688c5060613f428682e5009e129430a81270572186c85c86e10dce250c2bc88ff03923be412385dd03ee13841df80b5001a227c24d80710621049e52e84b314a903b6462850d01da02d4006818681db0b9418181c521ba245427e8c0300ee014c45790b8809f00040278419016a0c0c051c0b1062202fc44c404f80020054832804f08620c0c60180a302261fca051c2e509fa0c0c60180772172186c02680af1c76049c215895f014603b42ef838114f1049e057906514fe1064076ce3b05ca13f41818c0300ee02bc40780a31a1e369c1368cc88147013405184ca81c32a2c5448a4f1522103c54940a385ca13f41818c0300ee42e428680950902138c22080a3075e0754767858500a60b42051cc030606019c3f940958bb23dd203bc6e10dce250c2bc80531df1013e462830309fa143417280bb20ba18346fc87df01da06743538e3b039201dc2c1804e80b7016c04a4015802a028c00080e1094a00b6286843b09ee138c7af80d30242027c0928923104e1b9c038802d1c7d038617280010a1a005418180a3087613dc2718f5f01a60384090809f12460f0437585271df23acc7e5837910b50486045830305ca38ec188800d038e07d2082c2e50876185c7b5809f024a128c87a8ef907810386000808b06060054051850d087613dc2718f5f017641741de8b1f01f203cc0b889230622455c3ba868500e21bac1fa840b0a3620743b880e101c7016c18640e18562038404ac09514e903860b98a8681a714340098e8d1eae4044242801b0a9a38ea051c00100bf143421d84f709c63d7c17290c302022fb4058830300ae21ec25e809b0053149c77c8341177211c200ac029002a18540008e8701c642ca014c0150c2a017c34780a3000223f4057830f103a1dc4014830c80bf028c3db905d002a1294000805f07d63d5c71d84850096238202fc3030c0a417405d850d0fbe03dc0768e3b00ee127c37086e700bd028e000801501461854743850d0026034c56d82d70d1e038428182ed08fe2b52051c0010026028a078c42b0f31028e0008f570dce3a341818e8705ca10c420c8d7105620acc462818f029e0b346fa81f10ba6028a02dc09501e100a60828adb1b56297200ac02900b6038c00a40f195020a8453140e380020254148850d05ca038404580f1150230243758bdf022a038a078c2a114d203c453840e18a1a004c74380d301c1038e4bb828b059a19440fa4015912a00a2009cf570dce1b8474383030026071400a405b80b60004057802901c623f40828a5d05de2b6c27582d70ae9017e02f8b0b05a1041614d8a8314f603c616b8503116d038e1488001015e0c0c2868e8d1eae1b84373818f059a005421880d3083236a42478e3b0f6a2bb4070cbaf177a21945df40d385362a0c53f886514f102be181850d05ca30243758bdf1272045422f803e80b7016c000808b11fa23142868e8d1eae3a1c3158583015e2c2c2bb8121113e138c03384831ae60acc2dc88e2815f00047ab8e8d0c56160c0ae88e080b700041818e8d1eae3a1c37086e7031e0b3400a841900b5005600a84b48053000401480af012a3a1c53a40af800200a405786191d0e03161588d7a815f02bc5bf8be70d022f52057c67f170219ec5bd40a3816202d42a68310805300a434780010832146c4098ddb0146)) (q (ReplayFast.packedGroup 6 0x2acc1768fe3013629e20a2c0d300ae034600b8ab502b6000451d8a8905aa0bc418584fd0f9a376479286b901a605142738aa908763fb45588f6514f2143c5ef811509c6031c06480d1106e128a0a2c0171512000451d8ab5028a1e0a0adc01715122acc0a280ec82930b5c178850506d21c1c0eb87cf1bb2376c1948f24821f0bc41768bb0820b03cc47c40a389d6433a015c02b1c7501660a482a4802f07ac00b80590146043c28183ef102220747118771020a07a40f0815b228907a60fe8990821f016400b84e90a060fbc40987ed152208b44c940a380b2005c274810f0f0626940f08ad880b3005c00084e901a6290c6e58811103a3764711877100b229240828a3714720c3414d8fe31489016630f87ab01462f8c51b401781a6015c02c84e9021e005c16a85030f06091c5424017821e016400084e9131628dc524876f05da1e3c40e86bf0ee229148258b95143228d42e19123148e178425284c1085e005a087c0011472264c54b85030ede02ac08788130fda27dc802405989d2034c5ef801b017e093c02c850307de205c3c28783213a269202cc11500020bfc274898b14921dbc282878f0772204435c8e2303d20162127cbdf017e034c00d800113262a5c51c876f01563fe204dcbdf024a0ba427e82ff0116026c31a820f042220f449f8e5f007a0ad406a81d5049d09467708dca849f05640dc424785da39f202cc50f0262128c05f8058848b0454474424185ae12e211cc359145d08b62f3909e843f18c4816421d81e6300a0f2c63103c908260c2821684033ee460141ff857608e20fec2ed228907de311837a83df1414581874a83db18a4209885283d7108404841e9886e13520c6c5910319057e355810302bd079e52884b714b907962d5866283c7140c1f741d1883e10844cf40e18832038202fc2e500bd06ae17284ba83530b7c49c40f181e2256a0d3c4e9115906961718882833f0ab43d340618ace01820b6c50102d905a6270816881471034051419d88320dc2009c4190025066e161836e8333129c571418b8a061c2a0c4c2cd111905fe89086ce82f7000436a4173838a3d6a0b6c4e7123d0066253801882d3136c1ed415d85ce180c3a3415b85da29fa0a4cdcd1ec9050e2758142826f179409b414385ae21c209bc2e3026a04dc26c87410bf604f42c18e7481a7034c0a181458832265a00bc2d7002d050e20680d2827f3a0451c413585c604dc3a1412b8bc6429a093c5e3114d04765d18e811635043e5448a9506b228e2069c0d314a6034c08e810f05de116c55985030a71034e000811d024e28cc0698a5e824f0004087811d09d2140c5e4881d0ee204846d58a46823b033c0878001023a294c55a88bb09fe26f208ec11d09d20004067810f14c21e0c519411d8002033c08784e90a0622b45e488170f0a0472090c2ef228904764d28a4901563e42082c50f18122f7c30d810482270b8c3538740821f2a240878a950a060d640008a38821f293c54484e9019e2a5c17b879e821b0b5442c4105817e028a076c4eb12e5038e16a898a81c310344f540d38a060d62025c1690096011c601403d807a22c204ac1c50129026e2868c090dd6026a068c4bd1d95033608a86eb09c901fe42e807e818b1d9c69540b5834a3392057c36d1a9501fe5ef818900fd017e82e80bb00bd02b62c5865c8147140c7c2409583020254167409f97be045404dc2110515025611581831185024e26b8488811b11cc797825e81171434604407f97be44ec18840778a361e2406b4075987e34840cd8cfe80e334146ab819919c901be2928f1a80bf07bc3a681f50ace07ba02cc3470059015e2868ba880a71364843404f8d4216d4398404d85da0bbc4e1403b8876126403a8eca80670bb4526402f8cf6080a016c50307721034202402b817e00ac41340298a1a1bac6048029093d00ae1a388b28053186c1a38408803714341d340159a9632740688c468027105c2068a02801b343c1338d6680170714380400180260004006850d087613dc2718f5f05ca0c0c045800b218604045f68057016212f401483c080170004006802b0026005437586b90a1a0c0c0459065087613dc2718f5f00160484016805b0562129425e9157005e02ec82e87b70cda1184407858307ea133400d8e8d1a1219643d9401b9352006c4da402f9ebe0b940828095085e071406482150cbe06ac0f840158a1a10ec27b84e31ebe248c04f812080270004006805f087613dc7af80d2801b0054009800d0002143471d808b005e02bc7ab80330996120c0268e8d007618ac04a91170b06138c159815d0aa60474212404d8a1a13ec05d842d0cda0fd41988582806700040098015001a00bc7ab80af11fa203c0458e3b0016017432282e503a23a34689862b0b0615140ae884d19e2019c0388c631b36052402c8da90cb236da017c00b002a000400990650c3226844eb8f570dd6016c06240138002004c019802f007714347ab8e8d09060cd2017c0150002003471d80130066132c18182e5005e13f40268c030076013c03b90b8809f00040768c0309fa10c418182e5012a12042588067075e16147678053031d00be000800d1c76005400980330862002c2868e871eae3a34241809509c6047401788c50562016c30c8d7b1ae2275c4ad402f8dce0c0c28682e5005e087c0c78ed3059a) (ReplayFast.packedGroup 6 0x10ec0808bed0f2e02cc427817116ce3c5c1dd86970d56018c1a8900b0dce2b7a095c4210f05049e3cd896281970bc4275891901da129c21082d70a020c2c10188a70f9a37642a7911f0ea21b0c344409b9efa04aa019c0cb0066049c52581d102f60afc04d850114a6293482f88111bb23da40678a6083a328cc06782d5031f37ec53041278066032c3228127031e263c15f899703a213a41af89a5060605420c7c8db0195049e01980cb019e236c4d2898b0a0a0b5445f4033819600cc4c6898f13460bbc2758dab219e049c3ea898b132e1fec0bd819921862662019c0cb0c8a10ac46d8a5f149619245308259146605ec0c780331cfd09663248a6109d6433c48b831705da14041488a4d11ba1b52116c14f05be09647c580ef0cee05b2065c0cb045a29b452d8ad705de2e24557801703a213a436a8501019e39f456c82d50f1e290c363809b14fd08b6116827f2246263a13fd12314960bbc300801714ce1b5427484210a0239f416a9065146908b64d18a5f045a13fc56f422d91b23a320e9c6052269032e0e982d709d61ccc1168a6d133e296c0658dab05de242c73f87cf0faa140420581d1084e376c3fd8e8b155e2a840cc84a504e22aea116c733222208b45258a610196242c13f837f103909fe0cc809714a908b648e898f045a09be82d881c845b1ccc065890b055244444d284eb20ae06642528c831332170435189370e59074e0e9899f123a296a0e9c1d3045a3a3430d8a4d05722642116c1d3149a264427f8a8483a7074c16b84eb0e660bb411683950436242c280826f0522013c2528e8a84df1ccc48585010b6a0bb416b84eb1f2e24bc2ef87d50ff61d9428c422d845a09bc17682d71cf509be48d898c84770b5c275879b125d08b6176822d05220a6411d829d119a246433b84a504de09fa14ec17b0d8e447a13fca191b56170c3e6872d1bb22c12137c29102421f346ec8f250d721caa11dc4eb121a2692116c2ed05ae13ac7cb892f0bbe1f343ea8dd90ff608b428287510a32186c2058660845b13ac18789a483a713ac0e989cd121a2cda0e9c1d314da0bb416b84eb04760a4411684630b86141474588cd094a121a11dc2d7125e1f343ea8dd90ff613ac137817b04760c3c4e0426f9ed229ca11dca73117628d20e9ce8d0c36292c15c898e828f074c63a413784420b643e781370f7208ea09bc7cd0f9e1f0c6ed8146822702fc29d8e3a817b044c1718e8d026e18bc05e426d8a1e2302135c5df035909a6167820d051d012e17484fd1f82012a09ec3b904ad04de46881368227179409e8ebf0dd2044a133c5870371063617e8e5b071a06343ae425b8d8e2a0212bc5071fbd093e3ad87591dde163481886f509064042123d0df15e216a432e423d95b61af4564422d845a0a64722422d943a0a7c531420187ce1f3417788a083fb28bc14c8a8283d309fc88b41df83d20d4a0d2c29b0f0d043655681fd151e080408681df14fa08b40bf81a515a22b4c285824705fe0b5c27881c505262e5434586811bfa1f3433b8ab90c36376410c8f69018e032432a8ac2845b077c53e8201151e2ab45208247045a2b447408dd7172908b6149899d01562cb43e787ed1f7a3fb42ef8ab909da3eda0efc10d04022a3c55681fd012a2904123804114520b547dd8ad305e20a7c0a083050f9e1ea44ce80ab227e077c4fb8ad0821b08045478aad14b2043456882d7045a29f411e8ad3048e23ec5ca423d94fa08f4123ca6b000a267211ec21b1586141c746861b05de0a4c4ce8bc50fe20c12116d11115a61fe44ce410d84022a3c55681fd049e29f4123822d05aa0a4c110810d0f9e3ef47f487a90f7208f2127d065110e2b4c52090511339091e8328a40845b448c535420184022a3c56781fd155a26740028a6b209a2b4c49d8e4b15861f343e98dd90f0a08b453e86bf0f2508b604a8bdf148202fc8a44201951e2b3c556899d000a29ac15082d314b20bbc18287cf1bb6080481d8ad084032a3c567899d000a29ac1698a5905de0a8418287cd019e2bca0fec007133907ce1738609121d07a61aa81e883d7071417c8a0483d3163c71c821682e70b9400540bd9eae05cc37a4099813202f20e7c4eb214d04f62f281350a4a073a089c6e3065604f408941cf8c5e169a0c7c6d921721fac2c8822305fa063a012c1cb004905ce746862b209a3d5c18186690ce22e3416781cf219605ca0ebc2e30d3a411415482230bf617bc8a081a10f8d025617d82e5038a02520e3c6d90356235c3f5818d217106ce18180e71c75069631987571d7a3c8a0b9c3771c75056e111810117da351c15381a482a30b7c34e9045204217dc1be414585d23d6c10f81cd0365027604e83a102e5026e11182fb1f5a071c16f8ef90135041e05283c70401034e11182a721e614ec6b64041855605d4020864b1eb621cc5b540b1813a192c0b94095812a397c2ff82370346172204ac1c505f60b946ff80b1012a0b3c10980c90d6103460fa81f3059a071c0a8853b0511026e154869d1d8220640d0853b0719015e1dc861f08f6380a00bc0171512034c068899701361344273845b15523f8c02b88cb15622abc533842b05420c7c18684a50f9a1f4c71187bd106a051453c87030fb2041c0154145811638947de409b802e2a240008a3b05aa265c06880d3028a2abc281818b08fe)))) (q (q (q (ReplayFast.packedGroup 6 0x20444098dd91bb6067c0fc8adf03ba2b5a09ac2ff08ea38ec116813109ae0b842638833199a366c23e8dbf0de621141119007042e1f740c1827d030204d429f8324845b20ac1168216849f07dc23a8231003a250417082ff0202025c15980e703122fcc3ee8213049e0862157c4df08ea0acc37982af059a08647048e1522160ad62e684c90c250abe1578b2722820ce404942af89be08140498e5d08ce2d22153cadb15aa12e455842a583ee0a8e23a8940853b3d5c107863711910a6e64d8988853313f423288fe83670b3411181b284ff26ac7b489b884ef05e42d981bc81cf0b34073427185fe198c332820f21ba04e209ec43b09e60dac1dd813c84b30ef4188424fa1ba0a32117c0c9018e0bfc0df81bd041605543c8422d8426382c704858f07b908162eb85628407329c6cd83fd1b5107de118801d0daa005c0f4c2ff118a1f7c1d081b10621026e20f809a83a714a429286f883a3266448d8abe838f145c6968f1520be2ac20d5c419134503c622d81ab1a5a03c20d5c5011ef614642758ada834b13a402240a3957e2aec0518a3c833f2a4451c8a9506ae10ac4c9416b89d6139c55f402f8642194a00ec01d005e293a0b4c5311205059e339822e803b00bc00e8a6481c30d246ca40df998a350423e8d6081bb254c87040bd89c202f2062c157158d02f627988cf08e101d620c80c3080d00fe2168888803b059c01780bd003900ce05f8310803b0074170851106063a347ab90310b1a176c464893f002e05a427d824f1aa9007601f8075006603140e981ab08b603844078993152a2a4c5448d2d01860f1440888171516388c3c28bed003a029406e8a8700f6037a062c99300fe106428d88170f0a03145f680a50c41031620c851b1026376c01f8c01018901d6288803f121605a400b817b00ea00fc600850302d501d63ef851117da09645b380b30d5624a2019c993006611d420c80c300ea063604b894080eb01fc23a880f05663fec1c180a500f62fb42638075143d05ae28b88131bb6031654a8a8b14722034549407f895a2a4a019c03f0a220c0c485817b006601fc1598169018a276c4d68c2313e1031620c80c3018905a600b82e1094a1854080879702d22d9a062c51b07063fec409807b014a376c5f680c504ed02f60b3802f02d602f40e3880f029e0ab40db8e8d1d9e067a05ec1a5017a2a5451c81f7152105ae0b38511031a00bc0b58a74831b0aa436c818c82d700bc0b381a5017a287c0b58993152a2a443118204835326b45708af5122e2be20d2d111101e06a40d28a7483530e542da82ad20d50696888880f215e287a022c4ad0089047640888131bb2376c7b4811d1735059e017816682fb04945b14167952e13fc4c9403180622a820adcf6914e905462538ac0827b0cec19c8926821712b435e81ee81d30f545b340e396c603ec07487e2817b0b8c181869d02a21d04746817d0dfd00fe3aa80bc80670c0c5ef808b11ba1bac08a803f054e117a018c4c304e100be0178a4b006200bc4c64031805e00cc01880e302f6297474784190fa23dec5298ce7102204f452a40e394ba033c5198a610832217c3c18a4d09ce056c52a4031805e00cc52e8a5f05ae13ac20c85031cfa22dc1768a55012e2932017c02f131e00bc01880cf01c5041e28782e914362d9c352892c81c713fc5394031805e263c0178031103a1dc46d58a70806300bc48d8a70805f00c4017803301c6000436a87d1132e13a41dc81e31022095c747899881c70bbc083810b0daa140407184e713321cf45f685df014a0cf44c5410b9196042c273899882170bbc28180e2820f0174465845c81c7038c74540458d7a2e7a018c045000200bc01980310fa210c400980999d1e131c4198da8806305ec05e8d45013206940cc8811006237644be8adc8133180c05d905d222e059a018cd4505de204440e8dd90ee23e34018830d15822ad451882910842410c1164045806600bc1778045006600bc04c8107021606a427388db157506a6085802f0066026408382ef11b6290c55d82d5096615d2085c02f0066026408380bd0216139c0d2c4ff1581042e08584ff1491042e3cd8120820f1cf4465809717da177c36a80a5067a1064831829b146d026604c810702421f543fd830f09ce236c27f8c15017a305a083c8db09fe2ccc05e8b3481330b8c354873d17da44f42ef80a5067a236c5994045802e1b54280810b034a04cc00b84c70daa12b428082e31a5a3a2c4088813103a0b546ec87ff0ee228ec51e8f8d061a10e4524829105363cac0838a37044624fc63d80450131069639e809717da177c052833d1476080c51b410b948a2ac416a84e9164100be01981a5005e0004485850105de26844d184eb000211740d4402f821626844d182ef09d6052418588cd005e26943ea86770a221fec69686d5002e09644cc41a98292050c4d282a313120a6c0d48990834b00cc0e8817b000213fc177827f034a20cc56d8adf08320ae406188db20c6186c7fd8ad705460a6c85c80a5145e07a45414203884241ba0e8c2ef03a2242c101827f883239fa101c50105de06945238abf0832080a0d2c09717da029456d8a830832030c0d241d1923a074212cc43b02023c5c5f641d189fe0bbc0e88a4704b22afa101c2d50405096616a84190a06080e2738e7c83a3005c3ef88c50a1e) (ReplayFast.packedGroup 6 0xb8405c8027014617f432f4035898a011c19f402d800600b47ab8231003a0bfc7368e8d01aa00d4350821b0a220124156815700861cc407e80f7098a061c87f8b96809300b4118801d1d1a000c5c482e10fbe028c0018f570462007417f8e6d1d1a035401a861b043606cc04989150091028e17f80c70192083c3c840939eae38ec4788283006d00b60018231003a00b402fc22305fe0b8447a87dd08ed00b6118801d03d21b54001802d055a2e2402f80a301261c946aa409380062e240168291055a08c400e81e90daa017c05180ad0fbe0bfc049911500d200dc105824a80bf071402f4093805a029c118801d036207a436a87df00060ab41488b890146024c2bf80ad00d23c3c03580df0e3a3552056c5010ffa02b428b4093800600b4118801d03d21b5405387df05c20ab417f823f1e6205947e787dd0a5214940e98727098a02bc0498131045a17b42ac40af871618e410b827b01bd02b640e87710a020c340d440a7846200740f486d500062e24391825320ba028c6aa40699aae02d46234037988e42dc6ab402d8462007401b802d038a02ec6fa402d806e000c5c48231003a0b840f487df005a01a42e385b10b7a13141a1872b0df2089c498810904b901a601b8231003a1f7c01688f3074206c44b58177000607a43989131098900b60018b890462007401b81e90daa028c28084fb05c20bfc350869100d2171c2d887130e3e018c2a383bb044a09248a68123109e05dc016406980061a443508b890462007401b81e90daa028c3ef82e105fe01a406380c9024a254c2ab82cf0a8e08bc107820b1e6a02646aa40a38796054425382f10145026638a83930b3101a60018691046200740f480690e5e1be488d902c80d308c400e82ff00062e2410286910d4213ec0f484c500d206dc0df8179074a0e7c4424069846200740f484c505fe000c5c486910d420b84435854704ee0e9405740378462007417f82e1006e071405d869320b900de3ef84fb046200740f482e100062e2417f8073006e01a439480c5015a0862034c1d3164e0b34113911b043100de118801d00e61b5400182ff00d21c4c38f803680e70b8406380c90a7e0372034c231003a000c350816500e61a4417f8099014e01a40c283dd21be186c0248d2b0182355a053c231003a085c053861b009101ce1708231003a0bfc09285ed01ce44a43e580730535031616682c70189034e16682c7103103166148b26815b16140c88f631e2218e439583a3073a1472050cabb15163ec45604081946e3da4524405582b62a5a024ca19145e0dec5154047894e12ac54d4027818e03244b5857f055a0592010cabb1caa28f200fc86b0a8d002e360825b15b9000e0fb800308ea0632001c00b018a0b84118801d11fa41340fb850108ea0bfc37982a31d1e2fb40808ab708b6029438680a1012214644088813102e37643f68785003e034c05f80c7025a1bdc76380d70092011c001846f0d56068c010802701e216b44a4402788ea06d40df901d0b8a093a010ce8f056644cc0c488e5042a2bc4056400397da1bdc0238049004e3b1c05080a50202111c11884c906ba04440c985c5004206e400182110f161e3432e87770fc2177c0408fb700aa0c9c663411197da1bdc1599133191e057c0d1845710062392069d04d0de62adc08084f705c20bfc09884dd01a6087c03c80f108e211b42648397073e0052078c2ff0d56090c2a34079843e0b8403c8213043218b414686ab0891034e1598189187903160fb8475031a0312037c0d304460b84088806e818b002c118801d209a07dc23a86f3018a0a8a00fc993134a007c4d040c5956e00fc2e684c91aa900fe21681e5027200fc39f4025804a30f2039c8e71e1e045c0398808817b18c41044099987a0b340e587cb0aad024620c809080f30b3406283dc80d301a47978c3d08e61092037c53f21c1014655b8062807320243f281ae805b06746df829d0dba2c745d383571755008665d8021195d002e0fb847504620074028800b017e031c0648039002610c404c80f1024a204417080d31996388c09a86f31b6a11f46cb802d1dee0dcc7868aaf00de215201cc231003a002c0fb847500721f7c1d08b63128100e6092800b8462007402881f708ea0b8413e82a509ee2fb408080390a223a347ab8e3b0366002c31a86371bde028437a854b0d2e02f201cc2a517da08c400e805104fa07dc23a82ff0de600e45b1822d049e01e44278013086236d4665847d1b2d01e60bb808300f100e615281f708ea08c400e805104fa1bcc55b810117da0b8417f80e7007202840e28e31029e084c0f8827504c100e6118801d05fe07dc028827d007211d43798037845a355401b8d60807308c402882a5088e07dc23a84c906ba0cbc1e1801d05fe0b8413e80e70fba1bcc55b8101045a064c0fd82311a8234d465a80210072339419381570fb6018c320817902de341214ec35d0826447213ed07d01a5093e23a82b483bb16cc2df806280a301440928231003a03240fb847512822fb45b1884f0303004c4a6413585fe0a74746405183ee11d4118801d05fe093c71d8131026a040404b82b30de6062461e90c90302004c21880151b6a332c0288d70830308c400e82b3031230f400482191c123a3c23a822d09ba0b8428090c3055e0594205843304be0f9433b84a50a36)) (q (ReplayFast.packedGroup 6 0x26c5ca91111499028e52b8a4f14c224ec52e409994aa295c52d8a5f094e140404c409b8a06026c2068a528137005c52f8a5d0ec2295a027c4ab009d0266278809a80eb140c03a4069855601a2009c01302190246048810c812f04cc086409388b60432046c0eb02cd02261ef80e4810f08d4119816c810b050466d407980f22f4a037c50500dd020e08f852a80f32f94039cb51033101c63408be080df0bc4438406986021b6407a40618cee08d413588fe804b2f5c0128b2280bf0bdc0f6405188260c62027c41301c101261039096808f113474640279376009c4f9404380062c6420d403f9ed237345ca4039882e187c0f740358da63f6c145828908be060c16287c100c61a64573402f8bbe0294017402d85ba2492013c18b13dd00960c58bd2802b04fc544400d95562b247408a3e8013140400b81c68007000c118801d001223f40c040098006430c00640038006005415682a9001a009c74780090462007482686fb004900560068097046200740138009002e1b54280800d1d1e116c8268091002a1464023811c804b005c36a850108b619140488043006a00fa004c00300720ab400684f30462007401386a300121f7c1d0911516c610fc07d80e3076a04bc2388725067211541ec86648013000c01c82ad055200342798231003a009c35182ff001200b45b18131004a040426e80bd17da3c14238871d0e4a0ce41f1890500a100b60018231003a0034351803905520ab417f8e51005a04048828824805b08c400e8003001a1a8c013803905520ab4004802d1e1e0ed40ef82ff1ca20b343928101104a0184798865d06c6083401bc03714410026279833b0206210c004403984620074001800d0d46012413180390092000c118801d004e003417f82e11f9201e416690dc809308c400e800d0006025c27986a305fe04043ef818900e6097c7288f310b3a11c201ac519102237640278080804f00d4009802708b6005c48585010a3220743b8819f032e011e0068bed0e1a005c485850108b6000c3518231003a0bfc7e48c8f18f225ac0d990070a66005201cc17d074100d6001800d209210cc0ce8d4a805b1a8c17f850f097e038c1d0825916cd009e747800c803f13d41364015804e2922006c231003a0bfc00f8015001a071429185f304f100360068017000608c400e80150daa140400f8041209a0244891845b0a3220446ec805501021e0c013cab506b22b7a00fc01f046200740018015209a003417f8091005a0aa42b98026805b0054023801f0462007417f808d0072432200fc00d000608c400e8015209a007c154809111fa009e00b82310daa191437d80692246116c0278042803f003400b80030462007400a86d5209a0bfc0168091008e23f402f8049003e01a401a85c1004d01a65838a1914621e0c50f4035802e201c6cc803480930314024405f8462007447e8003085e017c2e0804880bf08c400e800305fe0b847f4807301fa43747cf87790346091a027c5010a3220743b888111bb2015482587831509012616682c7038a2c948a0865c808f003400b80030462007436a904d0c8a1bec33b869d008e23f40214047802e1b54280845b0a32204c6ed8d3b15be1e0c54a40439316291c51c80cb149100b60068091005a352a01cc0d3008500b60068017000608c400e80150daa0bfc205802d0072010c10c861b0cae411422d840b000608c400e904d085e17043988729094a1ae428d81ef10262ad456f89a50fda09cc47e8a488087003400b8231003a1b54280904d05fe0b3416381c503963fa4037845b0a322044409881d1bb21ea43b8808100aa0b54186830b228e07f42f5810e807f08e45114039802e000c118801d0daa102c016904d05fe034c63c8009043237b430d81d71936116c4c98d89134900b628080030462007482682ff0cee1a8434e869108b6068c28c82191022204c40e81c5039a37646ed877108ee020402a81f905aa2b7c0fe894a804f1314013400985fe00244738c3d02620b3416384d701fa404c1304027808e36a200fce3d1ded00560c0800d800600b45c48231003a0bfc00a85c3055a00340f487df098a009c04480c9017a05dc0db8157003e1cc2013c7df055a0bfc83f81bf037a05e40bb8039003f1a4412a801e801b08c400e802d002a000c15685c300822e24216802700f6020c04281e90daa00e433b86a10d22068c32f85df0272087c0bc80bf018e04942ab80a5007e0264006403f87962f7425381cf1c3a0742006c501007e06ac03b8cc9001a279201fc4eb0ed23a6a01cc8f311da25aa013c2ad0b860bfc5e6907f04ee06fc0bb815505c208bc0d8895312d61a442a34015800600541548231003a00b405c8039011e1a1c2e0842d007e3a140f286911f9a2d742cf87ad0fbe009c043818700d6137473a871d00e20f341014039846200740f486d5007213140238d5480731f7c118801d03d20b840018015055200b405c8b89209a17042168e8503ca09c47e7806900910056118801d005a02e400182e10126023c0218231003a000c01680b905c2024c26287df00e6017c5c4890b209a0bfc02480391c3e013c00a82851329024e01f8e850d22089c8a0404f885a131401a804f0b5219e447290df07ba1a445934049921614043fe83cd0a2e20446ec827f1aaa1c1400a4043846207a400e40278fbe) (ReplayFast.packedGroup 6 0xbb4519804f146d00b601b8027001e003401d86d51002186c034802d00922aea016c4eb085600b2034ca3d0093223c7d2403b8a0201cc51e89171575009e00780370206262a007c027006e00340678511004a291c56b81e1156600ec0078027006e009400680cf15ae00ec52381e1156613ec215830305a608c40248a5f008e013c541822105da0a4c5ca831f0f9a129425587c3154a0704197907908d2023408d82ce809f011c36c8e8d1e42186c06a83390112177c2ad864f12be20e42528771032e1cb2024c027004a033c46d8ad680770034067802502d600ec36a86d71002236c52f825105220a4c04f8a8280770034067816b157e009401b8a4703c22acc27d842b0a220b4c23a85010332129c21c80431cfa204418f8a5f05da0a7c26a8a83145e0edc03484e3045608a4222400f8daa1b5c5b384bf100200ec1dd83bd1dd2163c0074037801a033c012800102f614040248f5f009e4134746839522223d5c071861b0b6a17fc40786b900ea13ac043806b06721a7c8ab836302a600da043d04d05a6024428c881d0ee2258c04d404d809a26441498b9502861f5464187fb00d6078c4cb404f809205ec280800d019e0094169808709d6024c82e80bb06da1464409881d1bb61dc439c873b12c619dc2ef8f2d01e20eec19c832f08c20f4c12690b9212618f4528858f009d024e0bd84eb0a020b4c0098519103a1dc45ca8963016a024c53f80b1063628aa049cb95105a29e418680b1053e288a043c027009205ec2808001001a033c0128ad7010e236c03c8a5e810f2b5c21582d3012622d423f8519016a0bb440e8a830ee202c405e404982f600940248073010e4134746861b0133266415c8a54810f05ec280804900e60264012808709d60b4c1188abb085622d40628a5481332aa44168aba810f05ec0398998809305ec00680cf004a01248268e8d22223d5c30d86b900eb03ac4d1404984620004013800d019e00940bd850100920b4c0b5836d116a031452f404997ba0b4c3478ad7156611fc18f80b905da0a7c04c8a83016228ba013c0cf13450096006821b0a2200940138ba91521009e00680cf060614440138e8d072a19bc7ab861b0d7201244c940279522009601286d50a02033c0598075004e01e404380a7922e28e2044c04701e204645dd907909c210cc5be4087819e2a5203cc3030a2241740b98f5f01f20e840c384d301cd009e03a80cf0daa1404059864513e6009c16d8417120238aa03ac0cf0daa14043228075004e106454a8357147101d600680cf0daa14040598645004a02ec03c842b152a13ac16d85191c56204440985df1c46376c7968739076e0eec33b80f10672093485c861b00ea293a03cc6450a0227cc4e284eb05b6188c20b8dcb1c56204440985df1c46376c7968739076e19dc20180f10692029a012c6d5001a033c1818511010e0f2c0128079209a3a341ca866f1eae186c35c8048804b033c28080870a2208c432280b301120094062c30305ca41740e28e410fd102263228089004b031401240898a0202cc27d842b1802145c40b88350f0a2044711823120ba02ec07780d905b601cc7158b470bbe030c07e8623080e02243a940d9885630042808517102e20d43c288130ffe20447118bd7169a10e4228832101f902ce544882d1529021e4f9807313d9018650d84d3014a031c064821c8023177c30385f50c9e186c008402f89ce10ac1698501094e066421c847f063e204c15e80870f521ffc03087c5035a076c22783b7005d029605280b302260362053c32f13d1022e0458175014e18d40dc822b03b900a608a8bdf017e00a2019c0a5016e02cc01980d8801b033c00640a786021bac134808a805707cc080400d801a00ac16d84eb046200040bd80f70a0215940398a93157a038455882a70842413428c826f014d03862888f5f1526417407c80e114ba3d5c0b98281030d0386177847f1d162b5449585cc805700340158a5f15b62a5415089a302f612b418f904d15ad00ae0068a9515b60bbc64c87d50ff605ec07d8f7a801b003401589a1148a038452e818b209a2b52070ca9311a60482015c00d1fa6218c3b880e1001a3f4c43087fb1236264a006ca9515b60a8418687cd0f9e1f547118ddb0ff600ac00b80931a5a0032015c9a30a2206ac7bd851b061e1b5425284b709a205ac0158aa516ce0ef419b4109800628d4538818b14d9040e0c5899e82033ae40ba83c881fb188c31080750c9e02941db85df1fce138a07bc0f7131d03ee20c80f7934615944d040f58006263a036c01715122ffc05584e9200a168c211406b8b8210b41da832f09861ebc1d5806b109e3a240368b1481e33cb47f784c31b8901264858a9505b614a45278a7501860bcc1108049151217f40728a39096a070416040e581860f5a024c419018613ac28085b50a4e149429481c3178a28e43fb876d046e1efc40b80e50846287c2558bff02a6012454340eb85a614040d58a8314be0bb414980c3060a237c3e6851508f21dca072c29511a9038e1ad8f5681c30a8418640ad815a28e206fcadf0aca2b7206eca6d0c9229c206bc64914fd034e54580c580e62a52060caaf1caa28ea05ec31b145d0026001800907fe3b8205cc41f116902d65298a5b105a297a057c2d3116902b651f8a4912762912053ca5714be159452e409b949e))) (q (q (ReplayFast.packedGroup 6 0x70434d832f009900d601980090856007400888a3001a000c025850514ca29d451c8a9300b60ac416c8fbd19d235c43e483e9028d00ce0018a65003a0be4004842b00060044451804b09fa00342828a3905b2010c02384e70a3200e44088813102e1b546ec87b90f0a1b7c5ef8115048a00cc01a8a1f18060a440a08f8f01de07fa023c6fb114628e41e182e90e662a2c50d86a50d3639dc2fa81a1008e287c0a08cef19c2338c1f483e10cce0c7466c80a90aaa1a0c19640478556192c1e88fda8073010c174800d007239dc2ef90c6807311d4545843907960024215800d0a0a146440b88350086007400888a31472000c02582e909fa00e450f8085028222947de8cef19ae177c7a08ddf184d00e61e580090856003428285191026007486380390bbe1ae43e2894f076e04a414c4043801210ac00685051f7a177c02186d517be02fc30f90c70c9e13447c9883080870024215800d00fe187c4af401180222a42017c00100aa011c54440118026002400b86d5001a141454484e900861dba006c003001200740008a73005e2b7c27582db0022012456c85030832246c0068e7d103a0bb43b88a85063601045184049800200bc56f804902f6062c5244049802200242158001005e2b7c275800314e6007428080df1cfe146448b82ed103a2924542877101620c3414f8a30805f01243008001003a002402488a3149200440018a7305b20bfc56c842b005e1b540278a85172a1f4c3c28033180603bc04186771fd1013e004802f0daa000456c8011003a012427d82ff000629cc5ef81150192031c02781050dbe2b0401a84e705220942027c00115ba0a8418f8a0d12f203cc3cb404d9662440a017c04905d200040048ad9085600744518a490022000c53990bb15ba00bc6948ac08093000454b8001156a13a400480170a06108428c881d0ee21b540018a73003a2e54542804915b20c6c85d8a3100822b72024c001156a13a400480170a06108428c881d0ee2000c5398b95150a1b5400e81e1061a42ec524829f15ba02c4518400d8002000c56f888f0019011e733876e808720444098dd91c46015a010c4e7004100f600180d314c900ee5368e55146900c61698a348013000400489a513260bc401d89a309d600c40bd899b1316005c867899f007a01ac4ca841301d900f62758001134a03d403889988063002401d89a309d600044d2899305e2141407a801d08ea00fc0188991133200f44c590cf133e01044c4829f02863e5c64185eb00d6265a01ec9930002269407a803f132200ec4d184eb003a0254032403b800226944c9803d02f6266c4c580170c0200ea01ec009132600c47f68998807739544cf40318002269407a803f13220bc4169801d09ce129c0378b7518a60a4414f86b90c3620a44c44009801200044d289a1134613ac0a489928013002407a4025951624ec55e400980620024012817b1336264c4d0898b002e39544cf813b132a2da402840318012264c4cc89a100ba0b4c15084e700dd00960128008804f180c0ae81c51d721652012c03113250076012803b003a296c0008a61149e0bc452b8017004e05ec20c8a33228a1e0c07687d509ce297c3fd8a551fda04ec0f3851a803b00740128a4f05a600040c7403b88ea009400e8001007629844c68a4f014610647f680ed14bd00ee0128a55003a009452782d30002298417884e70a0a244a01bc50505e2052a013c98d004b009427f8026805b01ac5524029951206945494027805213ac012801d004e00b401b8073007602ec3028999163e017c4ca403b804a264c0d38996806f05ec0164029804a009c01680290c0a3ef44d1403192762682014c02520ca00a2016c98b1176264a014c9f3034e281a013c0250a0a00744c9893d133d009600e802505b600442758001024e2692012c00115be00944d2801111b6180456c40258002007400b86d50a022ad44d284e9084202bc54b401180022a5a006c00115be29cc7e98adc80132694000c001001a413400e4001800600345368009001a04240048027004a0c04006800102f6071417285010022417472080790fd10046538824114cd00260068a6d004a0024451804b05d214b4013800d005a004436a810714de140c215800d14d2139c0ec82511022205c02d83ff1c461e140144011801a14b4537800d0a5a10ac288804b05d23dec8318811102e0a4402d83ff0f0a20d4008806102ea13e453482870d66139c12b81d50ad20edc0dd8653007a0292016c00d131d00260068a6d004e0034004802b946a263c0f08a66801300940cd80170daa009c006801314ce29bc274906300120a44015805a80532f7c08a8029017e132c06d807b0115009e0068a64804b003400e400f89d2299a006c00d001e086c36a8025019e0e5482691111d1a186c7ab86b900ea01cc27585010b6a038c01b823101320134043806b0bfa0ce434f816102b2455c1b182b914a1003e288800d005a13dc00786d50dae005c21d8b6716e212fc4009011118e1262007c02d006e0094013800f09d6003406782d30a0200ec521908f155e00c452d804706da39fc28c82ed102629fc6ed86d91d1a3c8439d80d50bbe0ce404440319486423c557850109d636ac17780430f9e39fc2558ddb081600c201dc02d006e0094013800f09d60b4c006842b105a245c23f88b51476) (ReplayFast.packedGroup 6 0xe426480490086011c6d28d9502d20d4a01cc00d09e60064008803b065e14741f88053163e00341de8f57003201441ad874900aa005c0088025000a008c33e802b001a000400480210dc60cac37485b70ab2019c01c403b8e92015400b8025000a008c33e802b001a18142f885fd1eae0004195803a80ab007c02a904d006501560148011018600cc00680550fa20064017802305b63d5c35c911100420e5401282010176003c009405580020044017802305b200cc8888e8d209a008430d802905e60884072404583ea072415581a10089014605d800c809f10b4006404d8282000200ac0150025012e448903e802b01f400a4049882a0052023c4af0029011617d80d080870d2400a403d804a00841498022807700240104039816e213c29d81191cc900de01a8032803b007400c80358c020032019c007002100c61788fd8805f0014008402d8052007c6f180008057009400b801105420014011400180022902014c00114b1009e0008ab8804b00045474023800229aa010c00114f9007e0008ad2803b0004566401980022b4200bc001159d00560008a9e80270004514401180022672007c5ff1f390036000810c80170b4c04140078002001a004c2ed05b604dc183400580020012001c011030d000600e800900060034005800f000229c42758a6500261edc51a84190f05004e006800b0006000453884eb14ca052400786450012005c53386d5211e032a000c00f001a002400e80130002005427580190f6e106428285190f06207429e8a368033003400080150026002400b86d5007e29e421080ec802b002c0d58001001a1414009800b15062e543e68dd91f4e1ae401f82d3052637f430d87d50ff6242c00b805915b60884178800f003a146428d816b094a1f0c21d806b03820bfc2878737093238e441140018012106400f82db09d6002c0068505003a14644098ddb1fa61ce47d286770002242c00b84fb15262a2c6f0850f01f203fc5b38187077a05c2000c8111bb2004c0008054802700340048013002a006427584190c1d006600682f10016141452391450f9a1f546ec87fb1f4e06ac005800d0d72141428c851b02d6129400c8821121500660058009001a1dbc559800f08ea2bbc016823c802b002420c800b002a242c00f82db09d60034282801d0a32204c6ed8bdf1fa61ce47d280c9018e2a4c33b86551515005600484190026007c2b284eb001a141428c88131bb60054007800b0006002400e8a39007a2a4c0358a870082287c0b0808f028201f46134013803a0254007c00b001a002400780130042008c149801904762b5a011c0d71505004e006800b00121414009800f152200240bd800d0a0a0004215801f09d614644088dd900a9007e0058a94801f002c006800f003e008600180dc803f0db4007800b001a00640768ad680330b4c6fd800c801f002400685050016003c009ca95014e2a42007c00314ca060482e80bb001205ec00e82f900160034282803d152a2a447af80f905b610ac1d08e2b0362177c29d8b651e59002e0078601001500461d081b102e1002e1b680190022003400e800f1146004c174800b0042007c36a402180060bc401087cd1bb200047b480811caa29fa005c01900220034282800305e2007400788a300421f346ec8fa700260004158805b00163ef46b886d50a1e03a2009c00f0c02007400788a3001a0044178800300420db40094021a28a00c41854013803a003c00982e9003239dc2fa86a50d36068479080630306286c006801105e214143e687d51bb21fec3a8851b0c36129443b80f90742085a00cc36d0022007400788a3001a000c00c8a35032a29a200cc011003a003c451800d0042183a009c011003a003c451800d000600ec1b68011001a0bc4169830b0faa1fec00985050f9a37647d386b90a36129400c88210da90066008801d001e228c00682f105a60c2c3ea87fb0a36000423a8f151caa02b2009c00d0012004c2158ad506ce2aea009c0011f7a177c00685050a32139c050400f802200340018009003a005c36a8013001e0064011817f1fda025c012803f0d8e299c210878e804b29e40958a36804729bc01f8a80803300340088009002e1b54007801305d213f4001801d003205fc7f6809701221e0c3078a3480330bc4001801d156213a4210878310a6291430d8026801f0bc4001893b001e0112009c009002e1b54008800d0006004c00c802309d2299c01f8a7880470bc428280031eb21b1c53f814b14c50066009800d0022000c01180190c1e13a406040238012004c008800d000600740f5809d004613a453390b1155d008e28280030a3220743b88023115229b2011c2f1006e008c5154019805629b2008c0110c020044004801d003205fc7de8fed1472177c036401980120034544876f10261ea421084e9002e1b54017800314ca004417484fd003a01fc549802902160af415b861b004e012c51c80ab003200940198a1f0282076a019c01d05f2005c27e8001028a05d410a80bf018e049409682cd039a01dc1e084e3051e01ec21e82670ddd006635e801880232a4400e80090022228c174800d000610ac01982ff006a299453a8a3905ea0b6401c86d5003e2a2c273861f10a500e60018a6514ea088417a800100aa1b1c434886d1eb21fec2738aef0a361d8c5458a87094a)) (q (ReplayFast.packedGroup 4 0x7c322801d00420034012801b09e600e4000802f004600f40058009007e005c33b890b1bc2143c07c80ff000600b2007c015003e009401b800f005e0bc4015801104ca004c0c9800d002e0064011802905ae000401681fb02ea142c3658de91a0a00c431386250bd21aec0a6400f8066003c0208012801f003c0168010801f00cc006860500260b9405d800f0089006e0178023004a006c01b80188037009c00a801f0d0213bc5f04015806e0012009c02f001a00e400a816319ca006c0094039801a00a60088037004a0064002801f000e1edc5fd8028803701340114015802200e40478015007600dc00680250026008c00c8005053e007c178801b122200a401387b702c200040a08c26807710cc01cc011009e001a00dc2d71731002e33e8008800b00cc0068005005e008c3a48055002e006c0668021003219f401282970a222d9c1de813d1eae1ae400584a50e1e14f4428400b887638bc077800a803700bc01380050e92015400b801900460b6c0158025207e218c3b888590052006c5ca8020800b00443a48055002e006400686d5005600940028507004600ec0218039004e40fc21c84ef0952012c42b84d506420edc5be40438cfa141c7ab804f0d72010c023855f0e1e133c21440398e92015400b801900220014011867d0daa) (ReplayFast.packedGroup 0 0x22001c0078035000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29340 : (runProg 6 (evenMask 217) (s29340,get4 s29340 0) p29340).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h39 h64 h76 h78 h79 h80 h88 h103 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u79 (R u78 Z805 78) 79) 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u77 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u61 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u125 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have good : Claims4 f s29340 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1169 u24 24),(R Z4869 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u39 Z1996 39),Z5800,(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2774⟩,⟨⟨(R Z165 u12 12),(R (R Z4008 u72 72) u96 96),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1402,(R (R Z4999 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2217,Z6984,Z2217,Z2217⟩,Z2965⟩,⟨⟨(R u78 Z504 78),(R Z4350 u112 112),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u93 Z1594 93),Z5376,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2383 45),(R (R Z7572 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3056⟩,⟨⟨Z979,Z4716,Z979,Z979⟩,⟨Z1838,(R Z5606 u96 96),Z1838,Z1838⟩,⟨(R u49 Z2590 49),Z7735,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3771,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1255 29),(R (R Z4942 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2045,(R (R Z6736 u24 24) u88 88),Z2045,Z2045⟩,Z2796⟩,⟨⟨(R u65 Z239 65),(R (R Z4070 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1426,(R (R Z5017 u12 12) u76 76),Z1426,Z1426⟩,⟨Z2240,Z7121,Z2240,Z2240⟩,Z2987⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4454,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1712,(R Z5454 u96 96),Z1712,Z1712⟩,⟨(R u49 Z2496 49),(R (R Z7636 u24 24) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3093⟩,⟨⟨Z1003,(R (R (R Z4748 u12 12) u72 72) u76 76),Z1003,Z1003⟩,⟨Z1860,(R Z5660 u96 96),Z1860,Z1860⟩,⟨Z2649,Z7797,Z2649,Z2649⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3848,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1336,(R (R (R Z4961 u12 12) u76 76) u112 112),Z1336,Z1336⟩,⟨(R u109 Z2121 109),(R (R Z6823 u24 24) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2838 u103 103)⟩,⟨⟨Z303,(R (R Z4096 u12 12) u76 76),Z303,Z303⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z5041 u12 12) u76 76),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2276,(R (R Z7332 u24 24) u88 88),Z2276,Z2276⟩,Z3009⟩,⟨⟨Z894,(R Z4538 u96 96),Z894,Z894⟩,⟨Z1761,Z5531,Z1761,Z1761⟩,⟨(R u113 Z2520 113),(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨Z1042,(R Z4813 u72 72),Z1042,Z1042⟩,⟨(R Z1920 u103 103),Z5706,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2671,(R (R Z7841 u64 64) u128 128),Z2671,Z2671⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3878,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1358,(R (R Z4978 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2177,Z6863,Z2177,Z2177⟩,(R (R Z2890 u88 88) u128 128)⟩,⟨⟨(R u65 Z434 65),(R (R Z4119 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5316 u96 96),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2322 109),(R (R Z7509 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3037⟩,⟨⟨Z930,Z4611,Z930,Z930⟩,⟨Z1820,Z5570,Z1820,Z1820⟩,⟨(R u113 Z2552 113),(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3318⟩,⟨⟨(R Z1119 u24 24),(R Z4845 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1962,(R (R Z5745 u96 96) u112 112),Z1962,Z1962⟩,Z2736,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3730,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1173 u24 24),(R Z4886 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z2002 39),(R Z5810 u112 112),(R u39 Z2002 39),(R u39 Z2002 39)⟩,Z2778⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4016 u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1409,(R (R (R Z5003 u12 12) u76 76) u96 96),Z1409,Z1409⟩,⟨Z2222,(R (R Z7015 u64 64) u128 128),Z2222,Z2222⟩,Z2970⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4369,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5385 u112 112),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2394 45),(R (R Z7587 u64 64) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3067⟩,⟨⟨Z983,(R (R (R Z4735 u12 12) u72 72) u76 76),Z983,Z983⟩,⟨Z1848,Z5611,Z1848,Z1848⟩,⟨(R u113 Z2604 113),Z7748,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3799,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1292 93),(R (R (R Z4947 u12 12) u76 76) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2049,Z6795,Z2049,Z2049⟩,(R u39 Z2807 39)⟩,⟨⟨Z259,(R (R Z4075 u12 12) u76 76),Z259,Z259⟩,⟨Z1443,(R (R Z5022 u12 12) u76 76),Z1443,Z1443⟩,⟨Z2245,(R (R Z7162 u64 64) u128 128),Z2245,Z2245⟩,Z2991⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z4478,(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨Z1735,(R Z5489 u112 112),Z1735,Z1735⟩,⟨(R u113 Z2508 113),(R (R Z7641 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3100 u128 128)⟩,⟨⟨(R Z1014 u24 24),(R Z4786 u72 72),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1864,Z5669,Z1864,Z1864⟩,⟨Z2659,(R (R Z7802 u64 64) u128 128),Z2659,Z2659⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1343,(R (R Z4965 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2150,Z6831,Z2150,Z2150⟩,Z2843⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4103 u12 12) u76 76) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u93 Z1489 93),(R (R Z5045 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2293 u76 76) u112 112),Z7370,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3022⟩,⟨⟨Z906,Z4565,Z906,Z906⟩,⟨(R u39 Z1770 39),(R (R Z5537 u96 96) u112 112),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2524 49),(R (R Z7664 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3211⟩,⟨⟨(R u93 Z1077 93),(R Z4823 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1936,(R Z5715 u96 96),Z1936,Z1936⟩,⟨Z2675,(R (R Z7852 u64 64) u128 128),Z2675,Z2675⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1369,(R (R Z4984 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2183,(R (R Z6882 u64 64) u128 128),Z2183,Z2183⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z447 65),(R Z4272 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5342,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u45 Z2331 45),(R (R Z7521 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3043⟩,⟨⟨Z934,Z4658,Z934,Z934⟩,⟨Z1825,(R Z5579 u112 112),Z1825,Z1825⟩,⟨(R u113 Z2556 113),Z7706,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3331⟩,⟨⟨Z1131,(R (R Z4849 u72 72) u96 96),Z1131,Z1131⟩,⟨Z1966,(R Z5751 u96 96),Z1966,Z1966⟩,Z2752,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1193,(R Z4898 u72 72),Z1193,Z1193⟩,⟨(R u39 Z2034 39),(R Z5844 u112 112),(R u39 Z2034 39),(R u39 Z2034 39)⟩,Z2782⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z4034 u72 72),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1413,(R (R (R Z5008 u12 12) u76 76) u96 96),Z1413,Z1413⟩,⟨Z2229,(R (R Z7083 u24 24) u88 88),Z2229,Z2229⟩,Z2976⟩,⟨⟨(R u79 Z555 79),Z4396,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5415,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R (R Z7611 u64 64) u128 128),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,(R Z3078 u64 64)⟩,⟨⟨Z988,(R (R (R Z4739 u12 12) u72 72) u76 76),Z988,Z988⟩,⟨Z1852,Z5623,Z1852,Z1852⟩,⟨(R u113 Z2614 113),(R (R Z7762 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1307,(R (R Z4951 u12 12) u76 76),Z1307,Z1307⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),Z6807,(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,Z2820⟩,⟨⟨(R u78 Z281 78),(R (R (R Z4080 u12 12) u76 76) u96 96),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R (R Z1462 u76 76) u96 96),(R (R Z5026 u12 12) u76 76),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨Z2253,(R (R Z7227 u24 24) u88 88),Z2253,Z2253⟩,Z2995⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4506,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1750,(R Z5502 u112 112),Z1750,Z1750⟩,⟨(R u113 Z2512 113),(R (R Z7646 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3104 u128 128)⟩,⟨⟨Z1029,(R (R Z4794 u72 72) u112 112),Z1029,Z1029⟩,⟨Z1868,Z5679,Z1868,Z1868⟩,⟨Z2663,(R (R Z7814 u64 64) u128 128),Z2663,Z2663⟩,Z3536⟩⟩,⟨⟨⟨Z87,Z3864,Z87,Z87⟩,⟨Z1348,(R (R Z4969 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2158,Z6839,Z2158,Z2158⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z360,(R (R Z4108 u12 12) u76 76),Z360,Z360⟩,⟨Z1500,(R (R (R Z5049 u12 12) u76 76) u112 112),Z1500,Z1500⟩,⟨(R u45 Z2299 45),Z7490,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3028⟩,⟨⟨Z921,Z4584,Z921,Z921⟩,⟨Z1811,Z5547,Z1811,Z1811⟩,⟨(R u49 Z2528 49),(R (R Z7670 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z1095,(R Z4828 u72 72),Z1095,Z1095⟩,⟨Z1948,(R Z5724 u96 96),Z1948,Z1948⟩,(R u49 Z2682 49),Z3616⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z3974 u12 12) u72 72) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1383,(R (R Z4989 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2187,(R (R Z6958 u64 64) u128 128),Z2187,Z2187⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z4296 u112 112),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u29 Z1557 29),(R Z5366 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2337 45),(R (R Z7551 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3047⟩,⟨⟨Z960,Z4686,Z960,Z960⟩,⟨Z1829,Z5588,Z1829,Z1829⟩,⟨Z2575,(R (R Z7711 u64 64) u128 128),Z2575,Z2575⟩,Z3339⟩,⟨⟨(R Z1143 u88 88),(R (R Z4856 u72 72) u96 96),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1971,Z5760,Z1971,Z1971⟩,Z2763,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1198 u88 88),(R (R Z4937 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z2039 39),(R Z5853 u112 112),(R u39 Z2039 39),(R u39 Z2039 39)⟩,Z2786⟩,⟨⟨(R u65 Z226 65),(R Z4048 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1418,(R (R Z5012 u12 12) u76 76),Z1418,Z1418⟩,⟨Z2236,(R (R Z7107 u24 24) u88 88),Z2236,Z2236⟩,Z2983⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4416,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5441,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7631 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3086⟩,⟨⟨Z993,(R (R (R Z4744 u12 12) u72 72) u76 76),Z993,Z993⟩,⟨Z1856,(R Z5653 u96 96),Z1856,Z1856⟩,⟨Z2626,Z7776,Z2626,Z2626⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3832,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1328,(R (R (R Z4955 u12 12) u76 76) u96 96),Z1328,Z1328⟩,⟨(R u45 Z2084 45),(R (R Z6819 u24 24) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2834 u103 103)⟩,⟨⟨Z292,(R (R Z4086 u12 12) u76 76),Z292,Z292⟩,⟨(R u29 Z1470 29),(R (R (R Z5037 u12 12) u76 76) u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2265 u12 12),(R (R Z7247 u64 64) u128 128),(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z2999⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4516 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1755,(R Z5510 u96 96),Z1755,Z1755⟩,⟨(R u113 Z2516 113),(R (R Z7653 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R Z1038 u88 88),(R Z4798 u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5700 u112 112),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2667,(R (R Z7826 u64 64) u128 128),Z2667,Z2667⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1354,(R (R (R Z4974 u12 12) u76 76) u112 112),Z1354,Z1354⟩,⟨Z2166,Z6848,Z2166,Z2166⟩,Z2872⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4114 u12 12) u76 76),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1505 29),(R (R Z5053 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2314 109),(R (R Z7502 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3032⟩,⟨⟨Z925,Z4598,Z925,Z925⟩,⟨Z1815,(R Z5554 u112 112),Z1815,Z1815⟩,⟨(R u49 Z2532 49),(R (R Z7679 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z1114,(R Z4837 u72 72),Z1114,Z1114⟩,⟨Z1956,(R Z5737 u96 96),Z1956,Z1956⟩,(R u113 Z2719 113),Z3620⟩⟩,⟨⟨⟨Z139,(R Z4000 u72 72),Z139,Z139⟩,⟨Z1392,(R (R Z4993 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2198,(R (R Z6974 u24 24) u88 88),Z2198,Z2198⟩,Z2953⟩,⟨⟨(R u78 Z492 78),(R Z4326 u96 96),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u93 Z1590 93),(R Z5371 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2363 109),(R (R Z7567 u24 24) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3051⟩,⟨⟨Z969,(R Z4704 u112 112),Z969,Z969⟩,⟨Z1833,(R Z5599 u96 96),Z1833,Z1833⟩,⟨(R u49 Z2579 49),(R (R Z7729 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3357⟩,⟨⟨(R Z1147 u88 88),(R Z4864 u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1975,(R Z5780 u112 112),Z1975,Z1975⟩,Z2770,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1170 u24 24),(R Z4872 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u39 Z1998 39),(R Z5807 u112 112),(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z2775⟩,⟨⟨Z177,(R Z4012 u72 72),Z177,Z177⟩,⟨Z1406,(R (R Z5000 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2218,Z6985,Z2218,Z2218⟩,Z2967⟩,⟨⟨Z505,(R Z4352 u112 112),Z505,Z505⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5380,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7573 u24 24) u88 88),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3060⟩,⟨⟨Z980,Z4718,Z980,Z980⟩,⟨Z1845,(R Z5607 u96 96),Z1845,Z1845⟩,⟨(R u49 Z2591 49),(R (R Z7740 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3774,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1281 93),(R (R Z4943 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2046,(R (R Z6747 u64 64) u128 128),Z2046,Z2046⟩,(R u39 Z2797 39)⟩,⟨⟨(R Z244 u77 77),(R (R Z4071 u12 12) u76 76),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1431,(R (R Z5018 u12 12) u76 76),Z1431,Z1431⟩,⟨Z2241,(R (R Z7127 u64 64) u128 128),Z2241,Z2241⟩,Z2988⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4462,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1723,(R Z5457 u96 96),Z1723,Z1723⟩,⟨(R u49 Z2505 49),(R (R Z7637 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3094⟩,⟨⟨Z1004,(R (R (R Z4749 u12 12) u72 72) u76 76),Z1004,Z1004⟩,⟨Z1861,(R Z5661 u96 96),Z1861,Z1861⟩,⟨Z2650,Z7798,Z2650,Z2650⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1337,(R (R Z4962 u12 12) u76 76),Z1337,Z1337⟩,⟨(R u109 Z2122 109),(R (R Z6824 u24 24) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z2839 u103 103)⟩,⟨⟨(R u39 Z310 39),(R (R Z4099 u12 12) u76 76),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1484 93),(R (R (R Z5042 u12 12) u76 76) u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2282,(R (R Z7336 u24 24) u88 88),Z2282,Z2282⟩,Z3011⟩,⟨⟨Z895,(R Z4539 u96 96),Z895,Z895⟩,⟨Z1762,(R Z5532 u96 96),Z1762,Z1762⟩,⟨(R u113 Z2521 113),(R (R Z7661 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u29 Z1044 29),(R Z4814 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1924,(R Z5708 u96 96),Z1924,Z1924⟩,⟨Z2672,(R (R Z7842 u64 64) u128 128),Z2672,Z2672⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1359,(R (R Z4979 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2178,(R (R Z6868 u64 64) u128 128),Z2178,Z2178⟩,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨(R u65 Z440 65),(R (R Z4120 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1533 93),Z5317,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7510 u24 24) u88 88),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3038⟩,⟨⟨Z931,Z4616,Z931,Z931⟩,⟨Z1821,(R Z5572 u112 112),Z1821,Z1821⟩,⟨(R u113 Z2553 113),(R (R Z7696 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3325⟩,⟨⟨(R Z1121 u24 24),(R Z4846 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1963,(R (R Z5746 u96 96) u112 112),Z1963,Z1963⟩,Z2748,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1186,(R Z4887 u72 72),Z1186,Z1186⟩,⟨Z2030,Z5811,Z2030,Z2030⟩,Z2779⟩,⟨⟨(R Z190 u72 72),(R Z4023 u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1410,(R (R (R Z5005 u12 12) u76 76) u96 96),Z1410,Z1410⟩,⟨Z2223,Z7017,Z2223,Z2223⟩,Z2972⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4374,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5403 u112 112),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7596 u64 64) u128 128),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3068⟩,⟨⟨Z984,(R (R (R Z4736 u12 12) u72 72) u76 76),Z984,Z984⟩,⟨Z1849,Z5614,Z1849,Z1849⟩,⟨(R u113 Z2605 113),Z7749,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3800,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1293 93),(R (R Z4948 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2050,Z6800,Z2050,Z2050⟩,Z2815⟩,⟨⟨Z263,(R (R Z4076 u12 12) u76 76),Z263,Z263⟩,⟨Z1448,(R (R Z5023 u12 12) u76 76),Z1448,Z1448⟩,⟨Z2247,(R (R Z7171 u64 64) u128 128),Z2247,Z2247⟩,Z2992⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z4479,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨Z1736,(R Z5499 u112 112),Z1736,Z1736⟩,⟨(R u113 Z2509 113),(R (R (R (R Z7642 u24 24) u64 64) u88 88) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3101 u128 128)⟩,⟨⟨Z1019,(R Z4787 u72 72),Z1019,Z1019⟩,⟨Z1865,Z5670,Z1865,Z1865⟩,⟨Z2660,Z7806,Z2660,Z2660⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1344,(R (R Z4966 u12 12) u76 76),Z1344,Z1344⟩,⟨Z2151,Z6832,Z2151,Z2151⟩,Z2852⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z4104 u12 12) u76 76) u112 112),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1490 93),(R (R Z5046 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2294 u76 76) u112 112),(R (R Z7376 u64 64) u128 128),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3023⟩,⟨⟨Z907,Z4567,Z907,Z907⟩,⟨Z1789,(R Z5539 u96 96),Z1789,Z1789⟩,⟨(R u49 Z2525 49),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u93 Z1082 93),(R Z4824 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1937,(R Z5716 u96 96),Z1937,Z1937⟩,Z2676,Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1370,(R (R (R Z4986 u12 12) u76 76) u112 112),Z1370,Z1370⟩,⟨Z2184,(R (R Z6889 u24 24) u88 88),Z2184,Z2184⟩,(R u113 Z2927 113)⟩,⟨⟨(R u65 Z452 65),Z4278,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1553,Z5353,Z1553,Z1553⟩,⟨(R u45 Z2332 45),(R (R Z7530 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3044⟩,⟨⟨Z941,Z4660,Z941,Z941⟩,⟨Z1826,(R Z5580 u112 112),Z1826,Z1826⟩,⟨(R u113 Z2557 113),Z7707,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3333⟩,⟨⟨Z1139,(R (R Z4850 u72 72) u96 96),Z1139,Z1139⟩,⟨Z1967,(R Z5752 u96 96),Z1967,Z1967⟩,Z2754,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1195 u88 88),(R Z4901 u72 72),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z2035 39),(R Z5846 u112 112),(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z2783⟩,⟨⟨Z194,(R Z4036 u72 72),Z194,Z194⟩,⟨Z1414,(R (R (R Z5009 u12 12) u76 76) u96 96),Z1414,Z1414⟩,⟨Z2230,(R (R Z7094 u64 64) u128 128),Z2230,Z2230⟩,Z2978⟩,⟨⟨(R u79 Z556 79),(R Z4402 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5416,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2456 u64 64),(R (R Z7617 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3080⟩,⟨⟨Z989,(R (R (R (R Z4740 u12 12) u72 72) u76 76) u96 96),Z989,Z989⟩,⟨Z1853,Z5641,Z1853,Z1853⟩,⟨(R u113 Z2615 113),(R (R Z7767 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3827,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1321,(R (R Z4952 u12 12) u76 76),Z1321,Z1321⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),Z6812,(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,Z2822⟩,⟨⟨(R u78 Z282 78),(R (R Z4082 u12 12) u76 76),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R (R Z1464 u76 76) u96 96),(R (R Z5027 u12 12) u76 76),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨Z2254,(R (R Z7233 u24 24) u88 88),Z2254,Z2254⟩,Z2996⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4510,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1751,Z5503,Z1751,Z1751⟩,⟨(R u113 Z2513 113),(R (R Z7647 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3158⟩,⟨⟨Z1035,(R Z4795 u72 72),Z1035,Z1035⟩,⟨Z1869,Z5690,Z1869,Z1869⟩,⟨Z2664,(R (R Z7816 u64 64) u128 128),Z2664,Z2664⟩,Z3538⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨Z1349,(R (R Z4970 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2159,Z6841,Z2159,Z2159⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z366,(R (R Z4110 u12 12) u76 76),Z366,Z366⟩,⟨(R u29 Z1501 29),(R (R (R Z5050 u12 12) u76 76) u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2303 45),Z7495,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3029⟩,⟨⟨Z922,Z4588,Z922,Z922⟩,⟨(R Z1812 u103 103),Z5549,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2529 49),(R (R Z7671 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3255⟩,⟨⟨Z1101,(R Z4831 u72 72),Z1101,Z1101⟩,⟨Z1951,(R Z5734 u96 96),Z1951,Z1951⟩,(R u113 Z2708 113),Z3617⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z3975 u12 12) u72 72) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1384,(R (R Z4990 u12 12) u76 76),Z1384,Z1384⟩,⟨Z2188,(R (R Z6959 u24 24) u88 88),Z2188,Z2188⟩,(R u113 Z2939 113)⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z4310,(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u29 Z1564 29),(R (R Z5368 u96 96) u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2360 109),(R (R Z7560 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3048⟩,⟨⟨Z962,(R Z4696 u112 112),Z962,Z962⟩,⟨Z1830,Z5595,Z1830,Z1830⟩,⟨(R u49 Z2576 49),(R (R Z7717 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3341⟩,⟨⟨(R Z1144 u88 88),(R (R Z4857 u72 72) u96 96),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1972,(R Z5769 u112 112),Z1972,Z1972⟩,Z2764,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1199 u88 88),(R (R Z4939 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z2040 39),(R Z5863 u112 112),(R u39 Z2040 39),(R u39 Z2040 39)⟩,Z2787⟩,⟨⟨(R u65 Z227 65),(R (R Z4058 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1420,(R (R Z5014 u12 12) u76 76),Z1420,Z1420⟩,⟨Z2237,(R (R Z7110 u24 24) u88 88),Z2237,Z2237⟩,Z2984⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4418,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5443 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7633 u24 24) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3087⟩,⟨⟨Z997,(R (R (R Z4745 u12 12) u72 72) u76 76),Z997,Z997⟩,⟨Z1857,(R Z5654 u96 96),Z1857,Z1857⟩,⟨Z2628,(R (R Z7781 u64 64) u128 128),Z2628,Z2628⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3843,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1329,(R (R Z4957 u12 12) u76 76),Z1329,Z1329⟩,⟨(R u109 Z2110 109),(R (R Z6820 u24 24) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2835⟩,⟨⟨(R u78 Z293 78),(R (R Z4087 u12 12) u76 76),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u29 Z1473 29),(R (R Z5038 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2267 u12 12),(R (R Z7256 u64 64) u128 128),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3000⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4528 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1756,Z5519,Z1756,Z1756⟩,⟨(R u113 Z2517 113),(R (R Z7654 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z1039,(R (R Z4802 u72 72) u96 96),Z1039,Z1039⟩,⟨(R u109 Z1905 109),(R Z5701 u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2668,(R (R Z7829 u64 64) u128 128),Z2668,Z2668⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3875,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1355,(R (R Z4975 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2171,(R (R Z6855 u64 64) u128 128),Z2171,Z2171⟩,(R Z2887 u128 128)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4115 u12 12) u76 76),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1507 29),(R (R Z5054 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2315 109),(R (R Z7505 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3033⟩,⟨⟨Z926,(R Z4603 u112 112),Z926,Z926⟩,⟨(R Z1817 u103 103),Z5558,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2549 113),(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R Z1116 u24 24),(R (R Z4838 u72 72) u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1957,(R Z5740 u96 96),Z1957,Z1957⟩,(R u113 Z2720 113),Z3632⟩⟩,⟨⟨⟨Z141,(R Z4002 u72 72),Z141,Z141⟩,⟨Z1394,(R (R Z4995 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2203,(R (R Z6975 u24 24) u88 88),Z2203,Z2203⟩,Z2958⟩,⟨⟨Z495,(R Z4328 u96 96),Z495,Z495⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5372 u96 96),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7568 u24 24) u88 88),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3052⟩,⟨⟨Z970,(R Z4706 u112 112),Z970,Z970⟩,⟨Z1834,(R Z5601 u96 96),Z1834,Z1834⟩,⟨(R u49 Z2586 49),(R (R Z7731 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3359⟩,⟨⟨Z1148,(R Z4865 u72 72),Z1148,Z1148⟩,⟨Z1976,(R Z5782 u112 112),Z1976,Z1976⟩,Z2771,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3722,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1171 u24 24),(R Z4873 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u39 Z1999 39),(R Z5808 u112 112),(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z2776⟩,⟨⟨Z183,(R Z4014 u72 72),Z183,Z183⟩,⟨Z1407,(R (R Z5001 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2219,Z6994,Z2219,Z2219⟩,Z2968⟩,⟨⟨(R Z509 u76 76),Z4354,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5381,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2385 45),(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3061⟩,⟨⟨Z981,Z4728,Z981,Z981⟩,⟨Z1846,Z5608,Z1846,Z1846⟩,⟨(R u113 Z2602 113),Z7741,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1286 93),(R (R Z4945 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2047,Z6793,Z2047,Z2047⟩,(R u39 Z2801 39)⟩,⟨⟨Z247,(R (R Z4072 u12 12) u76 76),Z247,Z247⟩,⟨(R Z1437 u12 12),(R (R Z5019 u12 12) u76 76),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2242,(R (R Z7151 u64 64) u128 128),Z2242,Z2242⟩,Z2989⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z4464,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1733,(R (R Z5459 u96 96) u112 112),Z1733,Z1733⟩,⟨(R u113 Z2506 113),(R (R Z7638 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3098⟩,⟨⟨Z1005,(R (R (R Z4750 u12 12) u72 72) u76 76),Z1005,Z1005⟩,⟨Z1862,(R Z5662 u96 96),Z1862,Z1862⟩,⟨Z2651,Z7800,Z2651,Z2651⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3855,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1341,(R (R Z4963 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2133,(R (R Z6826 u24 24) u88 88),Z2133,Z2133⟩,Z2840⟩,⟨⟨(R Z321 u15 15),(R (R Z4100 u12 12) u76 76),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R u93 Z1485 93),(R (R Z5043 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2290 u76 76) u112 112),(R (R (R (R Z7342 u24 24) u64 64) u88 88) u128 128),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3012⟩,⟨⟨Z904,(R Z4550 u96 96),Z904,Z904⟩,⟨Z1763,(R Z5533 u96 96),Z1763,Z1763⟩,⟨Z2522,(R (R Z7662 u24 24) u88 88),Z2522,Z2522⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u93 Z1070 93),(R (R Z4815 u72 72) u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1930,(R Z5710 u96 96),Z1930,Z1930⟩,⟨Z2673,(R (R Z7847 u64 64) u128 128),Z2673,Z2673⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1360,(R (R (R Z4980 u12 12) u76 76) u96 96),Z1360,Z1360⟩,⟨Z2180,(R (R Z6873 u64 64) u128 128),Z2180,Z2180⟩,(R (R Z2892 u88 88) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4254,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5329 u96 96),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨Z2329,(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),Z2329,Z2329⟩,Z3041⟩,⟨⟨Z932,(R Z4655 u112 112),Z932,Z932⟩,⟨Z1822,(R Z5577 u112 112),Z1822,Z1822⟩,⟨(R u113 Z2554 113),(R (R Z7704 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3326⟩,⟨⟨Z1127,(R Z4847 u72 72),Z1127,Z1127⟩,⟨Z1964,(R Z5748 u96 96),Z1964,Z1964⟩,Z2749,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1187,(R Z4888 u72 72),Z1187,Z1187⟩,⟨(R u39 Z2032 39),Z5813,(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z2780⟩,⟨⟨(R Z191 u76 76),(R Z4024 u72 72),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1411,(R (R (R Z5006 u12 12) u76 76) u96 96),Z1411,Z1411⟩,⟨Z2224,(R (R Z7021 u64 64) u128 128),Z2224,Z2224⟩,Z2973⟩,⟨⟨(R u79 Z550 79),(R Z4378 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5408 u112 112),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2420 109),(R (R Z7604 u64 64) u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3072⟩,⟨⟨Z985,(R (R (R Z4737 u12 12) u72 72) u76 76),Z985,Z985⟩,⟨Z1850,Z5615,Z1850,Z1850⟩,⟨(R u113 Z2612 113),(R (R Z7753 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3813,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1299 93),(R (R Z4949 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2068,(R (R Z6805 u64 64) u128 128),Z2068,Z2068⟩,Z2817⟩,⟨⟨(R Z268 u14 14),(R (R (R Z4078 u12 12) u76 76) u96 96),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1454,(R (R (R Z5024 u12 12) u76 76) u112 112),Z1454,Z1454⟩,⟨Z2248,(R (R Z7203 u24 24) u88 88),Z2248,Z2248⟩,Z2993⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R Z4494 u112 112),(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨Z1737,(R Z5500 u112 112),Z1737,Z1737⟩,⟨(R u113 Z2510 113),(R (R Z7643 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3102⟩,⟨⟨Z1023,(R (R Z4788 u72 72) u96 96),Z1023,Z1023⟩,⟨Z1866,(R Z5675 u112 112),Z1866,Z1866⟩,⟨Z2661,(R (R Z7807 u64 64) u128 128),Z2661,Z2661⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1345,(R (R Z4967 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2152,Z6833,Z2152,Z2152⟩,(R Z2861 u64 64)⟩,⟨⟨Z354,(R (R Z4106 u12 12) u76 76),Z354,Z354⟩,⟨(R u93 Z1493 93),(R (R (R Z5047 u12 12) u76 76) u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2297 45),(R (R Z7382 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3024⟩,⟨⟨Z908,Z4575,Z908,Z908⟩,⟨Z1799,(R Z5540 u96 96),Z1799,Z1799⟩,⟨(R u49 Z2526 49),(R (R Z7667 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u93 Z1083 93),(R Z4826 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1940,(R (R Z5720 u96 96) u112 112),Z1940,Z1940⟩,Z2677,Z3614⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3885,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1380,(R (R Z4987 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2185,(R (R Z6905 u24 24) u88 88),Z2185,Z2185⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z455 u77 77),Z4290,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1554 29),(R Z5358 u112 112),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2334 45),(R (R Z7538 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3045⟩,⟨⟨Z958,Z4668,Z958,Z958⟩,⟨Z1827,Z5581,Z1827,Z1827⟩,⟨(R u113 Z2558 113),Z7708,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3335⟩,⟨⟨Z1140,(R (R Z4852 u72 72) u96 96),Z1140,Z1140⟩,⟨Z1968,(R Z5756 u112 112),Z1968,Z1968⟩,Z2757,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1196 u88 88),(R Z4902 u72 72),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z2037 39),Z5847,(R u39 Z2037 39),(R u39 Z2037 39)⟩,Z2784⟩,⟨⟨(R u1 Z195 1),(R Z4044 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1415,(R (R (R Z5010 u12 12) u76 76) u96 96),Z1415,Z1415⟩,⟨Z2231,(R (R Z7095 u24 24) u88 88),Z2231,Z2231⟩,Z2979⟩,⟨⟨(R u79 Z557 79),(R Z4404 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5426 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2457 u16 16),(R (R Z7622 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3081⟩,⟨⟨Z991,(R (R (R Z4741 u12 12) u72 72) u76 76),Z991,Z991⟩,⟨Z1854,(R Z5643 u112 112),Z1854,Z1854⟩,⟨(R u113 Z2616 113),Z7769,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1322,(R (R Z4953 u12 12) u76 76),Z1322,Z1322⟩,⟨(R (R Z2082 u72 72) u112 112),(R (R Z6817 u64 64) u128 128),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,Z2828⟩,⟨⟨(R u78 Z290 78),(R (R Z4083 u12 12) u76 76),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1465 u76 76) u96 96),(R (R Z5028 u12 12) u76 76),(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨Z2256,(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),Z2256,Z2256⟩,Z2997⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4513 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1752,Z5507,Z1752,Z1752⟩,⟨(R u113 Z2514 113),(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R Z1036 u88 88),(R Z4796 u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1870,(R Z5698 u112 112),Z1870,Z1870⟩,⟨Z2665,(R (R Z7817 u64 64) u128 128),Z2665,Z2665⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1351,(R (R Z4972 u12 12) u76 76),Z1351,Z1351⟩,⟨Z2164,Z6842,Z2164,Z2164⟩,Z2867⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4111 u12 12) u76 76),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1502 29),(R (R Z5051 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7500 u64 64) u128 128),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3030⟩,⟨⟨Z923,Z4595,Z923,Z923⟩,⟨(R Z1813 u103 103),Z5550,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2530 49),(R (R (R (R Z7672 u24 24) u64 64) u88 88) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z1102,(R Z4835 u72 72),Z1102,Z1102⟩,⟨Z1953,(R Z5735 u96 96),Z1953,Z1953⟩,(R u113 Z2713 113),Z3618⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z3976 u12 12) u72 72) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1385,(R (R (R Z4991 u12 12) u76 76) u96 96),Z1385,Z1385⟩,⟨Z2189,(R (R Z6971 u24 24) u88 88),Z2189,Z2189⟩,(R Z2942 u125 125)⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z4314,(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u29 Z1566 29),(R Z5369 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2361 109),(R (R Z7563 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3049⟩,⟨⟨Z967,(R Z4699 u112 112),Z967,Z967⟩,⟨Z1831,Z5596,Z1831,Z1831⟩,⟨(R u49 Z2577 49),(R (R Z7722 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3351⟩,⟨⟨(R Z1145 u88 88),(R (R Z4858 u72 72) u96 96),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1973,Z5770,Z1973,Z1973⟩,Z2768,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3764,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1200,(R (R Z4940 u12 12) u76 76),Z1200,Z1200⟩,⟨Z2041,(R Z5864 u112 112),Z2041,Z2041⟩,Z2792⟩,⟨⟨(R u65 Z232 65),(R (R Z4062 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1422,(R (R Z5015 u12 12) u76 76),Z1422,Z1422⟩,⟨Z2238,(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),Z2238,Z2238⟩,Z2985⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4435,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5444,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7634 u24 24) u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3088⟩,⟨⟨Z998,(R (R (R (R Z4746 u12 12) u72 72) u76 76) u112 112),Z998,Z998⟩,⟨Z1858,(R Z5656 u96 96),Z1858,Z1858⟩,⟨Z2646,(R (R Z7790 u64 64) u128 128),Z2646,Z2646⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3845,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1330,(R (R Z4959 u12 12) u76 76),Z1330,Z1330⟩,⟨(R u109 Z2115 109),(R (R Z6821 u24 24) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2836 u103 103)⟩,⟨⟨(R Z296 u72 72),(R (R Z4088 u12 12) u76 76),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1474 29),(R (R Z5039 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2270,(R (R Z7271 u64 64) u128 128),Z2270,Z2270⟩,Z3005⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4534 u96 96) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1759,(R Z5521 u96 96),Z1759,Z1759⟩,⟨(R u113 Z2518 113),(R (R Z7655 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3183 u61 61)⟩,⟨⟨(R Z1040 u88 88),(R Z4804 u72 72),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z1906 109),Z5702,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2669,(R (R Z7831 u64 64) u128 128),Z2669,Z2669⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3876,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1356,(R (R Z4976 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2174,Z6856,Z2174,Z2174⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4116 u12 12) u76 76),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1509 29),(R (R Z5055 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2318 109),(R (R Z7506 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3034⟩,⟨⟨Z927,(R Z4604 u112 112),Z927,Z927⟩,⟨Z1818,(R Z5567 u112 112),Z1818,Z1818⟩,⟨(R u113 Z2550 113),(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z3263 u125 125)⟩,⟨⟨(R Z1117 u24 24),(R Z4840 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1960,(R (R Z5743 u96 96) u112 112),Z1960,Z1960⟩,(R Z2731 u125 125),Z3633⟩⟩,⟨⟨⟨Z160,(R (R Z4006 u72 72) u96 96),Z160,Z160⟩,⟨Z1395,(R (R (R Z4997 u12 12) u76 76) u112 112),Z1395,Z1395⟩,⟨Z2209,(R (R Z6979 u24 24) u88 88),Z2209,Z2209⟩,Z2959⟩,⟨⟨(R u78 Z502 78),Z4343,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1592 93),Z5373,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z7570 u24 24) u88 88),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3054⟩,⟨⟨Z971,(R Z4708 u112 112),Z971,Z971⟩,⟨Z1836,(R (R Z5603 u96 96) u112 112),Z1836,Z1836⟩,⟨(R u49 Z2588 49),(R (R Z7732 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3372⟩,⟨⟨Z1161,(R Z4866 u72 72),Z1161,Z1161⟩,⟨(R u39 Z1984 39),Z5785,(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2772,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3729,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1172 u24 24),(R Z4874 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z2001 39),(R Z5809 u112 112),(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2777⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z4015 u72 72),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1408,(R (R (R Z5002 u12 12) u76 76) u96 96),Z1408,Z1408⟩,⟨Z2220,Z7009,Z2220,Z2220⟩,Z2969⟩,⟨⟨Z512,Z4366,Z512,Z512⟩,⟨(R (R Z1628 u24 24) u64 64),Z5383,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7582,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3062⟩,⟨⟨Z982,Z4730,Z982,Z982⟩,⟨Z1847,Z5610,Z1847,Z1847⟩,⟨(R u113 Z2603 113),(R (R Z7747 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3397⟩⟩,⟨⟨⟨Z35,Z3794,Z35,Z35⟩,⟨(R u93 Z1287 93),(R (R Z4946 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2048,(R (R Z6794 u24 24) u88 88),Z2048,Z2048⟩,(R u39 Z2804 39)⟩,⟨⟨Z250,(R (R Z4074 u12 12) u76 76),Z250,Z250⟩,⟨Z1441,(R (R Z5020 u12 12) u76 76),Z1441,Z1441⟩,⟨Z2243,(R (R Z7157 u64 64) u128 128),Z2243,Z2243⟩,Z2990⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z4472 u96 96),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨Z1734,(R Z5476 u112 112),Z1734,Z1734⟩,⟨(R u113 Z2507 113),(R (R Z7639 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3099 u128 128)⟩,⟨⟨Z1009,(R Z4785 u72 72),Z1009,Z1009⟩,⟨Z1863,Z5668,Z1863,Z1863⟩,⟨Z2652,Z7801,Z2652,Z2652⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3857,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1342,(R (R Z4964 u12 12) u76 76),Z1342,Z1342⟩,⟨Z2136,(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),Z2136,Z2136⟩,Z2841⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4102 u12 12) u76 76) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u93 Z1486 93),(R (R Z5044 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2291 u76 76) u112 112),(R (R Z7361 u64 64) u128 128),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3018⟩,⟨⟨Z905,Z4555,Z905,Z905⟩,⟨Z1765,(R Z5535 u96 96),Z1765,Z1765⟩,⟨(R u49 Z2523 49),(R (R Z7663 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z3209 u125 125)⟩,⟨⟨(R u93 Z1076 93),(R Z4819 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1931,(R Z5714 u96 96),Z1931,Z1931⟩,⟨Z2674,(R (R Z7850 u64 64) u128 128),Z2674,Z2674⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1368,(R (R Z4982 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2182,(R (R Z6877 u64 64) u128 128),Z2182,Z2182⟩,(R u49 Z2895 49)⟩,⟨⟨(R u65 Z446 65),(R Z4270 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1535 93),(R Z5335 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2330 45),Z7516,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3042⟩,⟨⟨Z933,(R Z4656 u112 112),Z933,Z933⟩,⟨Z1823,(R Z5578 u112 112),Z1823,Z1823⟩,⟨(R u113 Z2555 113),Z7705,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3328⟩,⟨⟨Z1128,(R Z4848 u72 72),Z1128,Z1128⟩,⟨Z1965,(R Z5750 u96 96),Z1965,Z1965⟩,Z2750,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1190,(R (R Z4896 u72 72) u112 112),Z1190,Z1190⟩,⟨(R u39 Z2033 39),(R Z5843 u112 112),(R u39 Z2033 39),(R u39 Z2033 39)⟩,Z2781⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z4030 u72 72) u112 112),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1412,(R (R (R (R Z5007 u12 12) u76 76) u96 96) u112 112),Z1412,Z1412⟩,⟨Z2225,(R (R Z7030 u64 64) u128 128),Z2225,Z2225⟩,Z2975⟩,⟨⟨(R u79 Z551 79),Z4394,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5409 u112 112),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z7605,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,(R Z3075 u64 64)⟩,⟨⟨Z986,(R (R (R Z4738 u12 12) u72 72) u76 76),Z986,Z986⟩,⟨Z1851,Z5616,Z1851,Z1851⟩,⟨(R u113 Z2613 113),(R (R Z7758 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1304,(R (R Z4950 u12 12) u76 76),Z1304,Z1304⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R Z6806 u24 24) u88 88),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,Z2818⟩,⟨⟨(R Z271 u14 14),(R (R (R Z4079 u12 12) u76 76) u96 96),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R Z1460 u76 76) u96 96),(R (R Z5025 u12 12) u76 76),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨Z2250,(R (R Z7214 u64 64) u128 128),Z2250,Z2250⟩,Z2994⟩,⟨⟨(R u79 Z768 79),(R Z4496 u112 112),(R u79 Z768 79),(R u79 Z768 79)⟩,⟨Z1749,(R Z5501 u112 112),Z1749,Z1749⟩,⟨(R u113 Z2511 113),(R (R Z7644 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3103 u128 128)⟩,⟨⟨Z1025,(R Z4789 u72 72),Z1025,Z1025⟩,⟨Z1867,Z5677,Z1867,Z1867⟩,⟨Z2662,(R (R Z7811 u64 64) u128 128),Z2662,Z2662⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1347,(R (R (R Z4968 u12 12) u76 76) u96 96),Z1347,Z1347⟩,⟨Z2157,(R (R Z6838 u64 64) u128 128),Z2157,Z2157⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z357,(R (R Z4107 u12 12) u76 76),Z357,Z357⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R (R Z5048 u12 12) u76 76) u112 112),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u45 Z2298 45),(R (R Z7489 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3026⟩,⟨⟨Z920,Z4576,Z920,Z920⟩,⟨Z1800,(R Z5541 u96 96),Z1800,Z1800⟩,⟨(R u49 Z2527 49),(R (R Z7668 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z1091,(R (R Z4827 u72 72) u96 96),Z1091,Z1091⟩,⟨Z1943,(R Z5722 u96 96),Z1943,Z1943⟩,Z2678,Z3615⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1382,(R (R Z4988 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2186,(R (R Z6947 u24 24) u88 88),Z2186,Z2186⟩,(R u113 Z2933 113)⟩,⟨⟨Z459,(R Z4294 u112 112),Z459,Z459⟩,⟨(R u29 Z1555 29),(R Z5363 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2335 45),(R (R Z7545 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3046⟩,⟨⟨Z959,Z4678,Z959,Z959⟩,⟨Z1828,(R Z5587 u96 96),Z1828,Z1828⟩,⟨Z2574,Z7710,Z2574,Z2574⟩,Z3337⟩,⟨⟨(R Z1142 u88 88),(R (R Z4855 u72 72) u96 96),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1969,Z5757,Z1969,Z1969⟩,Z2762,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1197 u88 88),(R Z4903 u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z2038 39),Z5851,(R u39 Z2038 39),(R u39 Z2038 39)⟩,Z2785⟩,⟨⟨(R u65 Z221 65),(R Z4046 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1417,(R (R (R Z5011 u12 12) u76 76) u96 96),Z1417,Z1417⟩,⟨Z2235,(R (R Z7106 u64 64) u128 128),Z2235,Z2235⟩,Z2982⟩,⟨⟨(R Z562 u76 76),Z4406,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5433,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7626 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3082⟩,⟨⟨Z992,(R (R (R Z4742 u12 12) u72 72) u76 76),Z992,Z992⟩,⟨Z1855,(R Z5645 u112 112),Z1855,Z1855⟩,⟨(R u113 Z2617 113),(R (R Z7775 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1327,(R (R Z4954 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2083,(R (R Z6818 u24 24) u88 88),Z2083,Z2083⟩,Z2831⟩,⟨⟨(R u78 Z291 78),(R (R Z4084 u12 12) u76 76),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u29 Z1468 29),(R (R Z5036 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2259,Z7240,Z2259,Z2259⟩,Z2998⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4515 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1753,Z5509,Z1753,Z1753⟩,⟨(R u113 Z2515 113),(R (R Z7652 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R Z1037 u88 88),(R Z4797 u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1871,(R Z5699 u112 112),Z1871,Z1871⟩,⟨Z2666,(R (R Z7822 u64 64) u128 128),Z2666,Z2666⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1353,(R (R Z4973 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2165,(R (R Z6847 u64 64) u128 128),Z2165,Z2165⟩,Z2869⟩,⟨⟨(R Z375 u16 16),(R (R Z4112 u12 12) u76 76),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1504 29),(R (R Z5052 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2313 109),(R (R Z7501 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3031⟩,⟨⟨Z924,Z4596,Z924,Z924⟩,⟨(R Z1814 u103 103),Z5552,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2531 49),(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z1105,(R Z4836 u72 72),Z1105,Z1105⟩,⟨Z1954,(R Z5736 u96 96),Z1954,Z1954⟩,(R u113 Z2714 113),Z3619⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3998 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1390,(R (R Z4992 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2197,(R (R Z6972 u24 24) u88 88),Z2197,Z2197⟩,Z2946⟩,⟨⟨(R u78 Z491 78),Z4322,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1568 29),(R Z5370 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7565 u64 64) u128 128),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3050⟩,⟨⟨Z968,(R Z4700 u112 112),Z968,Z968⟩,⟨Z1832,(R Z5598 u96 96),Z1832,Z1832⟩,⟨(R u49 Z2578 49),(R (R Z7726 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3352⟩,⟨⟨Z1146,(R Z4859 u72 72),Z1146,Z1146⟩,⟨Z1974,(R Z5779 u112 112),Z1974,Z1974⟩,Z2769,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3765,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1254,(R (R (R Z4941 u12 12) u76 76) u96 96),Z1254,Z1254⟩,⟨Z2044,(R (R Z6719 u24 24) u88 88),Z2044,Z2044⟩,(R u39 Z2795 39)⟩,⟨⟨(R u65 Z233 65),(R (R Z4064 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1424,(R (R (R Z5016 u12 12) u76 76) u112 112),Z1424,Z1424⟩,⟨Z2239,Z7120,Z2239,Z2239⟩,Z2986⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4446,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5449 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2492 49),(R (R Z7635 u24 24) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3092⟩,⟨⟨Z999,(R (R (R Z4747 u12 12) u72 72) u76 76),Z999,Z999⟩,⟨Z1859,(R (R Z5658 u96 96) u112 112),Z1859,Z1859⟩,⟨Z2647,(R (R Z7795 u64 64) u128 128),Z2647,Z2647⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3847,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1335,(R (R Z4960 u12 12) u76 76),Z1335,Z1335⟩,⟨(R u109 Z2116 109),(R (R Z6822 u24 24) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2837 u103 103)⟩,⟨⟨Z300,(R (R Z4095 u12 12) u76 76),Z300,Z300⟩,⟨(R u29 Z1477 29),(R (R Z5040 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2271,(R (R Z7319 u64 64) u128 128),Z2271,Z2271⟩,Z3006⟩,⟨⟨Z883,(R (R Z4536 u96 96) u112 112),Z883,Z883⟩,⟨Z1760,(R Z5527 u112 112),Z1760,Z1760⟩,⟨(R u113 Z2519 113),(R (R Z7657 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R Z1041 u88 88),(R Z4811 u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z1917 109),Z5705,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2670,(R (R Z7832 u64 64) u128 128),Z2670,Z2670⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3877,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1357,(R (R Z4977 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2175,(R (R Z6862 u64 64) u128 128),Z2175,Z2175⟩,(R Z2889 u88 88)⟩,⟨⟨(R u1 Z408 1),(R (R Z4118 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1531 93),(R (R Z5056 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2319 109),(R (R Z7507 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3035⟩,⟨⟨Z929,Z4608,Z929,Z929⟩,⟨Z1819,Z5568,Z1819,Z1819⟩,⟨(R u113 Z2551 113),(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3317⟩,⟨⟨(R Z1118 u24 24),(R Z4842 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1961,(R (R Z5744 u96 96) u112 112),Z1961,Z1961⟩,Z2734,Z3635⟩⟩,⟨⟨⟨Z164,(R (R Z4007 u72 72) u96 96),Z164,Z164⟩,⟨Z1396,(R (R Z4998 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2210,(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),Z2210,Z2210⟩,Z2962⟩,⟨⟨(R u78 Z503 78),Z4346,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5375,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨Z2382,(R (R Z7571 u24 24) u88 88),Z2382,Z2382⟩,Z3055⟩,⟨⟨Z972,Z4714,Z972,Z972⟩,⟨Z1837,(R Z5605 u96 96),Z1837,Z1837⟩,⟨(R u49 Z2589 49),Z7734,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3375⟩,⟨⟨Z1167,(R Z4867 u72 72),Z1167,Z1167⟩,⟨(R u39 Z1989 39),(R Z5797 u112 112),(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z2773,Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29340 ok29340)
