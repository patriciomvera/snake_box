import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s22789 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116561923440716) (lf 57349) (lf 57349)) (node (lf 106115288719541) (lf 1130531060959739942) (lf 106115288719541) (lf 106115288719541)) (node (lf 6376054815) (lf 7231862348601457147924) (lf 6376054815) (lf 6376054815)) (lf 141303956283609)) (node (node (lf 117110136283269) (lf 7822338313941447966760) (lf 117110136283269) (lf 117110136283269)) (node (lf 1581121) (lf 138004682965102) (lf 1581121) (lf 1581121)) (node (lf 15638257831) (lf 1107975676206120996) (lf 15638257831) (lf 15638257831)) (lf 3195139)) (node (node (lf 10847144907794660253702) (lf 9372026963314640552008) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15772262603) (lf 1044926379994693640) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590573) (lf 140750642348100) (lf 139104127590573) (lf 139104127590573)) (lf 3342663)) (node (node (lf 1581231) (lf 129752774836236) (lf 1581231) (lf 1581231)) (node (lf 118211661586583) (lf 107764488110092) (lf 118211661586583) (lf 118211661586583)) (lf 134706483601589) (lf 98966650126366))) (node (node (node (lf 4630618117) (lf 138552693194836) (lf 4630618117) (lf 4630618117)) (node (lf 1564861) (lf 138004280049768) (lf 1564861) (lf 1564861)) (node (lf 17248821465) (lf 140751985082388) (lf 17248821465) (lf 17248821465)) (lf 1024123)) (node (node (lf 100615985488007) (lf 9372062974519473537064) (lf 100615985488007) (lf 100615985488007)) (node (lf 11953940561512800755716) (lf 140753327317100) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108807751488355205487820872) (lf 8781541983078813581350) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3293453)) (node (node (lf 1333122667058085896) (lf 9150666041026793046100) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 129757137707204) (lf 1098986069003108360) (lf 129757137707204) (lf 129757137707204)) (node (lf 140203907735783) (lf 9003056051943247773766) (lf 140203907735783) (lf 140203907735783)) (lf 3440993)) (node (node (lf 16308953267) (lf 17181925390) (lf 16308953267) (lf 16308953267)) (node (lf 136903762026697) (lf 17181638668) (lf 136903762026697) (lf 136903762026697)) (lf 2023543) (lf 116559507521576))) (node (node (node (lf 2617434119) (lf 7084360459103108497438) (lf 2617434119) (lf 2617434119)) (node (lf 4362575925) (lf 1130534361507938372) (lf 4362575925) (lf 4362575925)) (node (lf 7047258149) (lf 140747555340310) (lf 7047258149) (lf 7047258149)) (lf 14093884496544902398014)) (node (node (lf 1269907) (lf 117659421818926) (lf 1269907) (lf 1269907)) (node (lf 1468229559387750471) (lf 5368807432) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 8855486620552901755048) (lf 1062957276547874884) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3227943)) (node (node (lf 11745468587) (lf 12349300744) (lf 11745468587) (lf 11745468587)) (node (lf 14430134419) (lf 130856380121096) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107241) (lf 140753461166160) (lf 132507192107241) (lf 132507192107241)) (lf 3309933)) (node (node (lf 101716973625493) (lf 118757658902550) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810643) (lf 1044925280483049486) (lf 1810643) (lf 1810643)) (lf 140204444672215) (lf 116559910174766))) (node (node (node (lf 9887797121270128132100) (lf 95668786282536) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4228309039) (lf 14496784464) (lf 4228309039) (lf 4228309039)) (node (lf 15369543845) (lf 118759605174308) (lf 15369543845) (lf 15369543845)) (lf 141304358904033)) (node (node (lf 10773348927599102173188) (lf 109964048269376) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 57729796874311) (lf 1044916484389896200) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129722662957) (lf 135254427238518) (lf 62129722662957) (lf 62129722662957)) (lf 3350935)) (node (node (lf 130304812884133) (lf 138005084798984) (lf 130304812884133) (lf 130304812884133)) (node (lf 9003002018649834406084) (lf 738671705165299724) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880275) (lf 1153052362060709992) (lf 16577880275) (lf 16577880275)) (lf 3187075)) (node (node (lf 11437260579116744491030) (lf 1062939682415673380) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510321741) (lf 108857020432398) (lf 6510321741) (lf 6510321741)) (lf 9372063017957162926262) (lf 1490998)))) (node (node (node (node (lf 1106053) (lf 139651667968076) (lf 1106053) (lf 1106053)) (node (lf 136902151184565) (lf 1130537658029604902) (lf 136902151184565) (lf 136902151184565)) (node (lf 17114587351) (lf 891813891221798932) (lf 17114587351) (lf 17114587351)) (lf 136905641107641)) (node (node (lf 954862087049461892) (lf 9298077839840896450600) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 175926223028284) (lf 1130533264412213352) (lf 175926223028284) (lf 175926223028284)) (node (lf 16577781959) (lf 140751985213476) (lf 16577781959) (lf 16577781959)) (lf 3326211)) (node (node (lf 127005875364007) (lf 136353133035596) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921869) (lf 140748628738056) (lf 44535388921869) (lf 44535388921869)) (node (lf 9298240007368016167084) (lf 1153049061109858372) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3244369)) (node (node (lf 1581229) (lf 17181138956) (lf 1581229) (lf 1581229)) (node (lf 9076798002144061571222) (lf 129754720993292) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136905641205973) (lf 1294366))) (node (node (node (lf 11074183301) (lf 136355548954736) (lf 11074183301) (lf 11074183301)) (node (lf 2056381) (lf 138004682702958) (lf 2056381) (lf 2056381)) (node (lf 1594336947366314084) (lf 1153055654958497812) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 2056435)) (node (node (lf 819742003734659206) (lf 9371846803936382615596) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 112713432342661) (lf 140753461534830) (lf 112713432342661) (lf 112713432342661)) (node (lf 108807751488355205487591464) (lf 1071947978161913894) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3424537)) (node (node (lf 12416524455) (lf 9298276037806919712880) (lf 12416524455) (lf 12416524455)) (node (lf 12396716473473078755400) (lf 1044943972181000200) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1144046262788374758) (lf 127557845188688) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3162467)) (node (node (lf 29140480991253) (lf 137998642053140) (lf 29140480991253) (lf 29140480991253)) (node (lf 1117012018962530504) (lf 140753326931980) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 69827109511255) (lf 138549740404776))) (node (node (node (lf 13355901063) (lf 9297978755151535980574) (lf 13355901063) (lf 13355901063)) (node (lf 8389107765) (lf 140754334285892) (lf 8389107765) (lf 8389107765)) (node (lf 7852564549) (lf 8707908120375079010326) (lf 7852564549) (lf 7852564549)) (lf 9445881521099734106334)) (node (node (lf 10551960982613777399822) (lf 139649654702126) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 127008023060679) (lf 90162369511432) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925227) (lf 1098987173078532166) (lf 1925227) (lf 1925227)) (lf 3457321)) (node (node (lf 15772016811) (lf 108862053597192) (lf 15772016811) (lf 15772016811)) (node (lf 64327135043605) (lf 1099005860212703240) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194345) (lf 140753059381352) (lf 16175194345) (lf 16175194345)) (lf 3375473)) (node (node (lf 134702859460773) (lf 140754333909014) (lf 134702859460773) (lf 134702859460773)) (node (lf 1827027) (lf 882796790993436686) (lf 1827027) (lf 1827027)) (lf 136905775308983) (lf 139649654702126))) (node (node (node (lf 9961448981879698046982) (lf 105564391079976) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8523341871) (lf 129752774836304) (lf 8523341871) (lf 8523341871)) (node (lf 7986815079) (lf 9002893903664964468772) (lf 7986815079) (lf 7986815079)) (lf 141304224751809)) (node (node (lf 99517413499013) (lf 138551351017536) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120437257) (lf 101166075904008) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792233005) (lf 1099005864776204392) (lf 68726792233005) (lf 68726792233005)) (lf 3473729)) (node (node (lf 61026049777679) (lf 16844439564) (lf 61026049777679) (lf 61026049777679)) (node (lf 9003002017000365523092) (lf 747687700647411724) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007157) (lf 1153056760375722092) (lf 2007157) (lf 2007157)) (lf 3441021)) (node (node (lf 105015777091751) (lf 1130537657895387172) (lf 105015777091751) (lf 105015777091751)) (node (lf 8389369933) (lf 14496169998) (lf 8389369933) (lf 8389369933)) (lf 206716307161204) (lf 109964048269376)))) (node (node (node (node (lf 1204363) (lf 1966192) (lf 1204363) (lf 1204363)) (node (lf 1116998273120780468) (lf 107764488822852) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 193520556818524) (lf 1098979474081218580) (lf 193520556818524) (lf 193520556818524)) (lf 136904835801273)) (node (node (lf 5838659603) (lf 136350717116456) (lf 5838659603) (lf 5838659603)) (node (lf 12953559225) (lf 1130538761970434152) (lf 12953559225) (lf 12953559225)) (node (lf 62129454243881) (lf 9076861023945032040484) (lf 62129454243881) (lf 62129454243881)) (lf 3178761)) (node (node (lf 1035923583082487942) (lf 9150666036628746534988) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 59928551661581) (lf 127555697704968) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007367613317292) (lf 1044943972181082182) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3539285)) (node (node (lf 1974441) (lf 12349300750) (lf 1974441) (lf 1974441)) (node (lf 123709622509781) (lf 1044943972181000204) (lf 123709622509781) (lf 123709622509781)) (lf 139104664461493) (lf 136350046027806))) (node (node (node (lf 1105927) (lf 139654889193596) (lf 1105927) (lf 1105927)) (node (lf 2056383) (lf 17181925560) (lf 2056383) (lf 2056383)) (node (lf 1925351) (lf 1062950677196406806) (lf 1925351) (lf 1925351)) (lf 14020088513050138345532)) (node (node (lf 963870386419851398) (lf 117659287601196) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 117111747289221) (lf 140753998405750) (lf 117111747289221) (lf 117111747289221)) (node (lf 136904835915977) (lf 140751985229862) (lf 136904835915977) (lf 136904835915977)) (lf 3490079)) (node (node (lf 15637749925) (lf 10401972232) (lf 15637749925) (lf 15637749925)) (node (lf 12396716473473078755400) (lf 140750776483848) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1144046262788341934) (lf 135254426697808) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3178857)) (node (node (lf 101716973740197) (lf 1062934734143586324) (lf 101716973740197) (lf 101716973740197)) (node (lf 761939) (lf 1044917583901540366) (lf 761939) (lf 761939)) (lf 69826975260727) (lf 112161729380396))) (node (node (node (lf 2751537157) (lf 131951999451166) (lf 2751537157) (lf 2751537157)) (node (lf 12685058221) (lf 1044943975603830854) (lf 12685058221) (lf 12685058221)) (node (lf 16443580645) (lf 7305658340891777351716) (lf 16443580645) (lf 16443580645)) (lf 9408965512754617893054)) (node (node (lf 1843359) (lf 9371846809433940754486) (lf 1843359) (lf 1843359)) (node (lf 117661167575174) (lf 108856348885000) (lf 117661167575174) (lf 117661167575174)) (node (lf 16040943819) (lf 129754720993360) (lf 16040943819) (lf 16040943819)) (lf 3391797)) (node (node (lf 59926403915789) (lf 14496784392) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704470319301) (lf 140753461166088) (lf 134704470319301) (lf 134704470319301)) (node (lf 17248952557) (lf 140753327816812) (lf 17248952557) (lf 17248952557)) (lf 3309941)) (node (node (lf 9002857885867424759956) (lf 138001058660388) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728715) (lf 1044926379994693646) (lf 1728715) (lf 1728715)) (lf 140204310323415) (lf 116560312827956))) (node (node (node (lf 1543675923) (lf 7527172394363048755240) (lf 1543675923) (lf 1543675923)) (node (lf 17114341567) (lf 138005219033168) (lf 17114341567) (lf 17114341567)) (node (lf 7449927751) (lf 8781541981979301953572) (lf 7449927751) (lf 7449927751)) (lf 9482770506747171700960)) (node (node (lf 1026919682631073957) (lf 9298077857433082495048) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 128106595147973) (lf 1044925280483049480) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127639725) (lf 1108015263054217324) (lf 139104127639725) (lf 139104127639725)) (lf 3195205)) (node (node (lf 16040452267) (lf 137999849668620) (lf 16040452267) (lf 16040452267)) (node (lf 12618104422856248672278) (lf 1044925280483049484) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 66528305913909) (lf 3383707)) (node (node (lf 135802102669463) (lf 101166211096614) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832804045) (lf 127557845188622) (lf 14832804045) (lf 14832804045)) (lf 136905775554777) (lf 117660629778496)))) (node (node (node (node (lf 1409359877) (lf 117661971955796) (lf 1409359877) (lf 1409359877)) (node (lf 516157) (lf 16845832272) (lf 516157) (lf 516157)) (node (lf 15101321433) (lf 1044916484390387732) (lf 15101321433) (lf 15101321433)) (lf 9187586568371679461560)) (node (node (lf 30238650327059) (lf 9298113868637915480104) (lf 30238650327059) (lf 30238650327059)) (node (lf 2105537) (lf 1130534364192292972) (lf 2105537) (lf 2105537)) (node (lf 66528037642313) (lf 1044936279760633894) (lf 66528037642313) (lf 66528037642313)) (lf 3326217)) (node (node (lf 22542605918217) (lf 139652204838996) (lf 22542605918217) (lf 22542605918217)) (node (lf 120960038027460) (lf 891820483057057800) (lf 120960038027460) (lf 120960038027460)) (node (lf 69826572574767) (lf 1071975471858434118) (lf 69826572574767) (lf 69826572574767)) (lf 3359067)) (node (node (lf 3691421747) (lf 138004279394318) (lf 3691421747) (lf 3691421747)) (node (lf 136904298930391) (lf 17180524556) (lf 136904298930391) (lf 136904298930391)) (lf 9298276040563618382004) (lf 105564391079976))) (node (node (node (lf 4764803079) (lf 95668115193886) (lf 4764803079) (lf 4764803079)) (node (lf 1400987) (lf 138003206406212) (lf 1400987) (lf 1400987)) (node (lf 1876069) (lf 118757322784790) (lf 1876069) (lf 1876069)) (lf 9445872513900345131196)) (node (node (lf 18790662152) (lf 9371810776238875213870) (lf 18790662152) (lf 18790662152)) (node (lf 1026932878649892996) (lf 90162369495048) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136905372803273) (lf 9076861025044543668262) (lf 136905372803273) (lf 136905372803273)) (lf 3260709)) (node (node (lf 1400875) (lf 90170355646472) (lf 1400875) (lf 1400875)) (node (lf 14430150867) (lf 134148203872264) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946257) (lf 1099005860212703312) (lf 62129856946257) (lf 62129856946257)) (lf 3309929)) (node (node (lf 134702322573477) (lf 140754333892628) (lf 134702322573477) (lf 134702322573477)) (node (lf 1007711) (lf 882795691481792526) (lf 1007711) (lf 1007711)) (lf 140204444672243) (lf 138550008840236))) (node (node (node (lf 5033287691) (lf 9150666011339979096094) (lf 5033287691) (lf 5033287691)) (node (lf 4362592311) (lf 1130534361642156102) (lf 4362592311) (lf 4362592311)) (node (lf 15906676933) (lf 8781397866791225835556) (lf 15906676933) (lf 15906676933)) (lf 141304359002305)) (node (node (lf 29140078370853) (lf 9298113876334496874550) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 130849265795080) (lf 1646665) (lf 1646665)) (node (lf 68727060930667) (lf 127557845844072) (lf 68727060930667) (lf 68727060930667)) (lf 3424567)) (node (node (lf 130303739125925) (lf 129752774836232) (lf 130303739125925) (lf 130303739125925)) (node (lf 134704738771093) (lf 108856348885004) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986913395) (lf 140753864687732) (lf 7986913395) (lf 7986913395)) (lf 3342711)) (node (node (lf 1499191) (lf 137999715794980) (lf 1499191) (lf 1499191)) (node (lf 1663131) (lf 127555697704974) (lf 1663131) (lf 1663131)) (lf 9372063017957968363734) (lf 138550545711156))) (node (node (node (lf 7748434236364146507923) (lf 9150485872852442087464) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226783) (lf 138004280311912) (lf 12819226783) (lf 12819226783)) (node (lf 6912794663) (lf 1044925280483409956) (lf 6912794663) (lf 6912794663)) (lf 9482770504547611443392)) (node (node (lf 1368103) (lf 131954818023496) (lf 1368103) (lf 1368103)) (node (lf 127556839325892) (lf 101166210138120) (lf 127556839325892) (lf 127556839325892)) (node (lf 139104396091597) (lf 891820483728162884) (lf 139104396091597) (lf 139104396091597)) (lf 3162439)) (node (node (lf 1071961176664260774) (lf 16844980236) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 122610110881991) (lf 891803990382395404) (lf 122610110881991) (lf 122610110881991)) (lf 136905641320661) (lf 3539327)) (node (node (lf 9076653869361651925142) (lf 137999850012710) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338135) (lf 1108013059601661966) (lf 6510338135) (lf 6510338135)) (lf 136905775456473) (lf 139650862661696))))) (node (node (node (node (node (lf 90117) (lf 131955086458956) (lf 90117) (lf 90117)) (node (lf 101717107974313) (lf 1062940781927301158) (lf 101717107974313) (lf 101717107974313)) (node (lf 8523603999) (lf 738671708118220820) (lf 8523603999) (lf 8523603999)) (lf 141303956283577)) (node (node (lf 98966046916740) (lf 7896125290236420390952) (lf 98966046916740) (lf 98966046916740)) (node (lf 175926223028284) (lf 138005219836022) (lf 175926223028284) (lf 175926223028284)) (node (lf 16577847527) (lf 140748494864420) (lf 16577847527) (lf 16577847527)) (lf 3219847)) (node (node (lf 10847144912192706764806) (lf 9372062992111659581512) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 13758980235) (lf 1062940778772611080) (lf 13758980235) (lf 13758980235)) (node (lf 130307497500845) (lf 1044953873959944260) (lf 130307497500845) (lf 130307497500845)) (lf 3293515)) (node (node (lf 1974447) (lf 138004547862540) (lf 1974447) (lf 1974447)) (node (lf 135804116066455) (lf 12348686348) (lf 135804116066455) (lf 135804116066455)) (lf 139104933028069) (lf 100066161770526))) (node (node (node (lf 2483200005) (lf 131955757547606) (lf 2483200005) (lf 2483200005)) (node (lf 1548467) (lf 129754721378412) (lf 1548467) (lf 1548467)) (node (lf 1153045214564942040) (lf 8707908119275567382548) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 1040507)) (node (node (lf 118208171532423) (lf 7527172396562072010796) (lf 118208171532423) (lf 118208171532423)) (node (lf 11953940565910847266820) (lf 140754334613612) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 108807751488355205487820840) (lf 9002902911963730853926) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3162383)) (node (node (lf 1333122667058069512) (lf 9298239993616737894484) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 62127843418185) (lf 140750642249736) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735727) (lf 1153049061244076102) (lf 140203907735727) (lf 140203907735727)) (lf 3490145)) (node (node (lf 16308920467) (lf 738675560972320788) (lf 16308920467) (lf 16308920467)) (node (lf 136904298930377) (lf 1071984262045827084) (lf 136904298930377) (lf 136904298930377)) (lf 69827109511283) (lf 117659019165736))) (node (node (node (lf 4764917767) (lf 9371756724247253647390) (lf 4764917767) (lf 4764917767)) (node (lf 4362575917) (lf 1130537660042870852) (lf 4362575917) (lf 4362575917)) (node (lf 7852630117) (lf 1044953870872936470) (lf 7852630117) (lf 7852630117)) (lf 14093884496544365527102)) (node (node (lf 1269899) (lf 131953073193006) (lf 1269899) (lf 1269899)) (node (lf 1468229558448218118) (lf 14495612936) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 9150634525732254580904) (lf 140750643200068) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3260711)) (node (node (lf 11611234443) (lf 16845832200) (lf 11611234443) (lf 11611234443)) (node (lf 16309182611) (lf 17181638664) (lf 16309182611) (lf 16309182611)) (node (lf 141303419363565) (lf 1108019656671526992) (lf 141303419363565) (lf 141303419363565)) (lf 3162479)) (node (node (lf 134702591025317) (lf 1044920335768289302) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810635) (lf 1071946878649925646) (lf 1810635) (lf 1810635)) (lf 140204444672183) (lf 131953073193006))) (node (node (node (lf 1207006484530044938) (lf 7527082322370501181480) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 4228309023) (lf 16846094416) (lf 4228309023) (lf 4228309023)) (node (lf 9003074085041038983332) (lf 1044936279626416164) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 141304358904001)) (node (node (lf 10773348927599370608644) (lf 9371846814931498893376) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 44535120453641) (lf 1062930883167813640) (lf 44535120453641) (lf 44535120453641)) (node (lf 68727060930637) (lf 17181638840) (lf 68727060930637) (lf 68727060930637)) (lf 3375425)) (node (node (lf 1062952877763674276) (lf 138005219033096) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8117540287063797563540) (lf 1044916484389896204) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880243) (lf 9076870070726705397868) (lf 16577880243) (lf 16577880243)) (lf 3219847)) (node (node (lf 11437512784544503578646) (lf 1130533259848810532) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8389402717) (lf 118760543928334) (lf 8389402717) (lf 8389402717)) (lf 9372058511608756486326) (lf 136351656640566)))) (node (node (node (node (lf 1204357) (lf 1736788) (lf 1204357) (lf 1204357)) (node (lf 136901614280873) (lf 1130538757541249062) (lf 136901614280873) (lf 136901614280873)) (node (lf 14967038111) (lf 101165002522644) (lf 14967038111) (lf 14967038111)) (lf 141303956185305)) (node (node (lf 116560313360516) (lf 9371864816135868874792) (lf 116560313360516) (lf 116560313360516)) (node (lf 21475369022) (lf 1071984265065775208) (lf 21475369022) (lf 21475369022)) (node (lf 16577781927) (lf 8707908128071660404772) (lf 16577781927) (lf 16577781927)) (lf 3449251)) (node (node (lf 127005338427527) (lf 138552156323916) (lf 127005338427527) (lf 127005338427527)) (node (lf 59928820162629) (lf 108863999754248) (lf 59928820162629) (lf 59928820162629)) (node (lf 8855504637150434525356) (lf 9076861041537218084932) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3293521)) (node (node (lf 16174817453) (lf 17181925388) (lf 16174817453) (lf 16174817453)) (node (lf 9076770979996205891734) (lf 17181376524) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136905641205941) (lf 116558836432926))) (node (node (node (lf 13221666949) (lf 138554572243056) (lf 13221666949) (lf 13221666949)) (node (lf 1564851) (lf 138005085356148) (lf 1564851) (lf 1564851)) (node (lf 1892581) (lf 738672807629848598) (lf 1892581) (lf 1892581)) (lf 2056427)) (node (node (lf 963857191810515078) (lf 112161729380396) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 125908377215173) (lf 140754334629998) (lf 125908377215173) (lf 125908377215173)) (node (lf 108807751488355205353373736) (lf 1098969576328790054) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3359007)) (node (node (lf 15637749927) (lf 9372081032898448162936) (lf 15637749927) (lf 15637749927)) (node (lf 1513262256791060552) (lf 1062958370958917640) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 9372026984762366017710) (lf 129756868477008) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3195235)) (node (node (lf 64324987412517) (lf 118757658886164) (lf 64324987412517) (lf 64324987412517)) (node (lf 1117015867454570696) (lf 738671705165299726) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 69827109511223) (lf 95669054717996))) (node (node (node (lf 13356032135) (lf 109961766567966) (lf 13356032135) (lf 13356032135)) (node (lf 8389107757) (lf 138001997496390) (lf 8389107757) (lf 8389107757)) (node (lf 7852564517) (lf 1153049058022850582) (lf 7852564517) (lf 7852564517)) (lf 9445881521099734106302)) (node (node (lf 14966579351) (lf 9371810779537410097204) (lf 14966579351) (lf 14966579351)) (node (lf 118210990497927) (lf 91262015356936) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449976939) (lf 140750777417798) (lf 7449976939) (lf 7449976939)) (lf 3391789)) (node (node (lf 15771984011) (lf 138001997414408) (lf 15771984011) (lf 15771984011)) (node (lf 12544308438262509879364) (lf 140753058463752) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17248952559) (lf 1071986468182671468) (lf 17248952559) (lf 17248952559)) (lf 3482023)) (node (node (lf 134702322458773) (lf 747687708499165220) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827019) (lf 891803990382395406) (lf 1827019) (lf 1827019)) (lf 140204310421719) (lf 105565196386356))) (node (node (node (lf 1215988393071165446) (lf 8855301938875533361192) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 8523341855) (lf 138004547862608) (lf 8523341855) (lf 8523341855)) (node (lf 7047274567) (lf 891802891542118436) (lf 7047274567) (lf 7047274567)) (lf 141304224686305)) (node (node (lf 125906229502117) (lf 139650862661696) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 891802890870751240) (lf 57729259970569) (lf 57729259970569)) (node (lf 110016382146554406048989228) (lf 1108013064030961768) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3506497)) (node (node (lf 11142328850567594852390) (lf 85222083428364) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9003002018649834291348) (lf 882795691481792524) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 68727597867123) (lf 9076897093423981297774) (lf 68727597867123) (lf 68727597867123)) (lf 3506557)) (node (node (lf 105015777091735) (lf 1130538757407031332) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305045) (lf 127550328799246) (lf 15101305045) (lf 15101305045)) (lf 206716307161192) (lf 112163071557696)))) (node (node (node (node (lf 80273610948740) (lf 2031736) (lf 80273610948740) (lf 80273610948740)) (node (lf 1116994424628740264) (lf 138001864130628) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1585320401457348688) (lf 140749837598740) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 9445854497302812360920)) (node (node (lf 3691241495) (lf 138549740404776) (lf 3691241495) (lf 3691241495)) (node (lf 1581241) (lf 140753058881640) (lf 1581241) (lf 1581241)) (node (lf 62129454227529) (lf 1153052357497307172) (lf 62129454227529) (lf 62129454227529)) (lf 3211529)) (node (node (lf 1035927981128999046) (lf 9298276018015710412876) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 130305886871749) (lf 129754720993288) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 1062958370958999622) (lf 1957999) (lf 1957999)) (lf 3359063)) (node (node (lf 1974465) (lf 16845832206) (lf 1974465) (lf 1974465)) (node (lf 119311441764553) (lf 1071965570347876364) (lf 119311441764553) (lf 119311441764553)) (lf 139104664330421) (lf 138549069316126))) (node (node (node (lf 1006706695) (lf 6715398556030482104350) (lf 1006706695) (lf 1006706695)) (node (lf 1466539) (lf 1130512371275055172) (lf 1466539) (lf 1466539)) (node (lf 1990887) (lf 1071957876451164182) (lf 1990887) (lf 1990887)) (lf 141304224719085)) (node (node (lf 7896026205551422750854) (lf 98967723868206) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125907840311429) (lf 140754334695542) (lf 125907840311429) (lf 125907840311429)) (node (lf 136905372803301) (lf 8707908129171172032550) (lf 136905372803301) (lf 136905372803301)) (lf 3178789)) (node (node (lf 128105521160357) (lf 16844423176) (lf 128105521160357) (lf 128105521160357)) (node (lf 1728595) (lf 14496169992) (lf 1728595) (lf 1728595)) (node (lf 1144045712696983726) (lf 17181638736) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3211625)) (node (node (lf 101716973740181) (lf 1130533258775068692) (lf 101716973740181) (lf 101716973740181)) (node (lf 1007709) (lf 1071939182068416526) (lf 1007709) (lf 1007709)) (lf 65428660084791) (lf 1409068))) (node (node (node (lf 4899282953) (lf 139648580960286) (lf 4899282953) (lf 4899282953)) (node (lf 16980091061) (lf 1130531063107223622) (lf 16980091061) (lf 16980091061)) (node (lf 15638241477) (lf 747687703466000420) (lf 15638241477) (lf 15638241477)) (lf 141304359002361)) (node (node (lf 1843393) (lf 116560447045686) (lf 1843393) (lf 1843393)) (node (lf 126457260597382) (lf 5368823816) (lf 126457260597382) (lf 126457260597382)) (node (lf 16040943787) (lf 130854232637520) (lf 16040943787) (lf 16040943787)) (lf 3424565)) (node (node (lf 11068532865973856059428) (lf 16846094344) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 117112149942421) (lf 1108019656671526920) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248952553) (lf 1099009165458571374) (lf 17248952553) (lf 17248952553)) (lf 3252619)) (node (node (lf 9002839869819446395028) (lf 891802896575283236) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056403) (lf 1071947978161569806) (lf 2056403) (lf 2056403)) (lf 140204310323383) (lf 123157382692916))) (node (node (node (lf 10134659219) (lf 109962437656616) (lf 10134659219) (lf 10134659219)) (node (lf 12819292335) (lf 17181139024) (lf 12819292335) (lf 12819292335)) (node (lf 7449927719) (lf 9002902910864219226148) (lf 7449927719) (lf 7449927719)) (lf 9482770506747171700928)) (node (node (lf 1026915284316102788) (lf 9371864833728054919240) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 128107668906183) (lf 1062939679260966920) (lf 128107668906183) (lf 128107668906183)) (node (lf 130307900154029) (lf 140753461772398) (lf 130307900154029) (lf 130307900154029)) (lf 3227973)) (node (node (lf 12819226791) (lf 12349300748) (lf 12819226791) (lf 12819226791)) (node (lf 119311441748167) (lf 1062939679260966924) (lf 119311441748167) (lf 119311441748167)) (lf 68727329169461) (lf 3408255)) (node (node (lf 135801968320663) (lf 138001058676774) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353237) (lf 130856380121102) (lf 16980353237) (lf 16980353237)) (lf 136905775554745) (lf 131954281152576)))) (node (node (node (node (lf 2483101701) (lf 123159530176596) (lf 2483101701) (lf 2483101701)) (node (lf 516147) (lf 14497022107) (lf 516147) (lf 516147)) (node (lf 17248821471) (lf 140747421122580) (lf 17248821471) (lf 17248821471)) (lf 9445854497302006923448)) (node (node (lf 100615985488019) (lf 9150666016837537234984) (lf 100615985488019) (lf 100615985488019)) (node (lf 1613893) (lf 1130537662727225452) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 140749837746214) (lf 66528037642281) (lf 66528037642281)) (lf 3178765)) (node (node (lf 57727112241189) (lf 131955757547606) (lf 57727112241189) (lf 57727112241189)) (node (lf 129756131049668) (lf 107757508788232) (lf 129756131049668) (lf 129756131049668)) (node (lf 69826438324271) (lf 140751985492038) (lf 69826438324271) (lf 69826438324271)) (lf 3318163)) (node (node (lf 12282405043) (lf 129752774836238) (lf 12282405043) (lf 12282405043)) (node (lf 136903762043081) (lf 127557845188620) (lf 136903762043081) (lf 136903762043081)) (lf 9150688575524852891828) (lf 109962437656616))) (node (node (node (lf 1543626759) (lf 8855220868584682405918) (lf 1543626759) (lf 1543626759)) (node (lf 2056363) (lf 1130531062973005892) (lf 2056363) (lf 2056363)) (node (lf 7315726437) (lf 1044917583902015510) (lf 7315726437) (lf 7315726437)) (lf 9445872513900345000124)) (node (node (lf 18790645768) (lf 109962840309806) (lf 18790645768) (lf 18790645768)) (node (lf 1026937276696404100) (lf 91262015340552) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 136904835670185) (lf 9076870032243798425638) (lf 136904835670185) (lf 136904835670185)) (lf 3309861)) (node (node (lf 3154485291) (lf 137999715434504) (lf 3154485291) (lf 3154485291)) (node (lf 16309199059) (lf 17180524552) (lf 16309199059) (lf 16309199059)) (node (lf 62129856913489) (lf 1108013059601662032) (lf 62129856913489) (lf 62129856913489)) (lf 3342697)) (node (node (lf 103916265447589) (lf 738675561106538518) (lf 103916265447589) (lf 103916265447589)) (node (lf 778267) (lf 891802890870751246) (lf 778267) (lf 778267)) (lf 136905775538391) (lf 100067235512366))) (node (node (node (lf 111062084173963) (lf 9298275992726942973982) (lf 111062084173963) (lf 111062084173963)) (node (lf 4362592303) (lf 1130537660177088582) (lf 4362592303) (lf 4362592303)) (node (lf 15906676901) (lf 1153012775078117412) (lf 15906676901) (lf 15906676901)) (lf 141304358969585)) (node (node (lf 10773132750418941878276) (lf 9371900852629469298742) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 44535120453701) (lf 17179983880) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129722712141) (lf 129756869099628) (lf 62129722712141) (lf 62129722712141)) (lf 3359035)) (node (node (lf 12684992677) (lf 138004547862536) (lf 12684992677) (lf 12684992677)) (node (lf 134705007206597) (lf 5368823820) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577896691) (lf 140753998905462) (lf 16577896691) (lf 16577896691)) (lf 3424633)) (node (node (lf 65424633258023) (lf 118758262923300) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956932425629850) (lf 17181376526) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9372063017957968363702) (lf 139650057355316))) (node (node (node (lf 1220629) (lf 9298059825442386935848) (lf 1220629) (lf 1220629)) (node (lf 17114325167) (lf 129756868862060) (lf 17114325167) (lf 17114325167)) (node (lf 16040927463) (lf 1062939679261327396) (lf 16040927463) (lf 16040927463)) (lf 9482761497348356702400)) (node (node (lf 30239724216359) (lf 136352864600136) (lf 30239724216359) (lf 30239724216359)) (node (lf 127557845983430) (lf 891803990382395400) (lf 127557845983430) (lf 127557845983430)) (node (lf 139104396091565) (lf 8560181070686570725444) (lf 139104396091565) (lf 139104396091565)) (lf 3211591)) (node (node (lf 11745468585) (lf 14496784396) (lf 11745468585) (lf 11745468585)) (node (lf 135804250415303) (lf 91264834125836) (lf 135804250415303) (lf 135804250415303)) (lf 136905641320629) (lf 92369580261406)) (node (node (lf 9076626847213796245654) (lf 118758397141030) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8523620447) (lf 140753058463758) (lf 8523620447) (lf 8523620447)) (lf 136905775456441) (lf 1638472))))) (node (node (node (node (node (lf 90119) (lf 136353133035596) (lf 90119) (lf 90119)) (node (lf 136901614297269) (lf 1130533259983028262) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101321431) (lf 1153011674492731412) (lf 15101321431) (lf 15101321431)) (lf 136905641238745)) (node (node (lf 116558232961156) (lf 8855355982071061905448) (lf 116558232961156) (lf 116558232961156)) (node (lf 175926223028284) (lf 17181925592) (lf 175926223028284) (lf 175926223028284)) (node (lf 16040911047) (lf 1044953871812460580) (lf 16040911047) (lf 16040911047)) (lf 3227907)) (node (node (lf 10847144912193109417990) (lf 9372081006510169096264) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15772246155) (lf 1071947978161569800) (lf 15772246155) (lf 15772246155)) (node (lf 139104127393965) (lf 1071975471724216388) (lf 139104127393965) (lf 139104127393965)) (lf 3178833)) (node (node (lf 1417385) (lf 138004682096652) (lf 1417385) (lf 1417385)) (node (lf 9076798002144061571270) (lf 14497021964) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 139104933028053) (lf 105563719991326))) (node (node (node (lf 4630683653) (lf 136353804124246) (lf 4630683653) (lf 4630683653)) (node (lf 1548459) (lf 138004548485228) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 1153049057888632852) (lf 843877) (lf 843877)) (lf 2072827)) (node (node (lf 118209782210711) (lf 109962706092076) (lf 118209782210711) (lf 118209782210711)) (node (lf 117111747322053) (lf 1130537662861443182) (lf 117111747322053) (lf 117111747322053)) (node (lf 108807456308923179341512744) (lf 118758396526630) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3211535)) (node (node (lf 11342766245) (lf 9298276022413756923988) (lf 11342766245) (lf 11342766245)) (node (lf 62128917192781) (lf 108857020432392) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485231) (lf 9076861042636729712710) (lf 140203773485231) (lf 140203773485231)) (lf 3514795)) (node (node (lf 1089971177462849682) (lf 138001058529300) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1008925627905638600) (lf 140753058463756) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 66528440377431) (lf 131952670539816))) (node (node (node (lf 4765048839) (lf 100066161770526) (lf 4765048839) (lf 4765048839)) (node (lf 8389140541) (lf 1130538759554515012) (lf 8389140541) (lf 8389140541)) (node (lf 7315693637) (lf 1071975468637208598) (lf 7315693637) (lf 7315693637)) (lf 141304358953199)) (node (node (lf 1302559) (lf 136351119769646) (lf 1302559) (lf 1302559)) (node (lf 12027736550504451858438) (lf 127550328242184) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9150666052579047833768) (lf 108863999836230) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3309863)) (node (node (lf 15772000427) (lf 107762541953032) (lf 15772000427) (lf 15772000427)) (node (lf 1089988771796639890) (lf 1062977062656868360) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16175194349) (lf 1062977069904658536) (lf 16175194349) (lf 16175194349)) (lf 3285391)) (node (node (lf 134702591025301) (lf 1062934734277804054) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056413) (lf 1098968476816801806) (lf 2056413) (lf 2056413)) (lf 136905775440087) (lf 136351119769646))) (node (node (node (lf 1207006484530044932) (lf 7084369471799921393704) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 8523341879) (lf 127553751547984) (lf 8523341879) (lf 8523341879)) (node (lf 1892455) (lf 140749837729828) (lf 1892455) (lf 1892455)) (lf 141304224751857)) (node (node (lf 99517413531813) (lf 112163071557696) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259986953) (lf 1098960780235292680) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930605) (lf 1062977067757174888) (lf 68727060930605) (lf 68727060930605)) (lf 3408193)) (node (node (lf 1433647) (lf 17181138952) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406036) (lf 82468740972556) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16309182643) (lf 1153052362329145452) (lf 16309182643) (lf 16309182643)) (lf 3391869)) (node (node (lf 101717107957927) (lf 1071946881670430756) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241820749) (lf 1044943972181000206) (lf 6241820749) (lf 6241820749)) (lf 2039929) (lf 138550679928886)))) (node (node (node (node (lf 1138823) (lf 1753174) (lf 1138823) (lf 1138823)) (node (lf 136902151184553) (lf 140748629696550) (lf 136902151184553) (lf 136902151184553)) (node (lf 17114587295) (lf 118759605043220) (lf 17114587295) (lf 17114587295)) (lf 141303956185273)) (node (node (lf 1237015) (lf 117659019165736) (lf 1237015) (lf 1237015)) (node (lf 21475369020) (lf 1130534363923857512) (lf 21475369020) (lf 21475369020)) (node (lf 15503777959) (lf 8781695104366632828964) (lf 15503777959) (lf 15503777959)) (lf 3547567)) (node (node (lf 819750800968704134) (lf 139651667968076) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 44535388872717) (lf 12348686344) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298240007368015970476) (lf 1153051260133146692) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3391829)) (node (node (lf 1974445) (lf 90170355646478) (lf 1974445) (lf 1974445)) (node (lf 9076798002144061472918) (lf 140750642249740) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 136905641074869) (lf 117658348077086))) (node (node (node (lf 13221798021) (lf 138555109113976) (lf 13221798021) (lf 13221798021)) (node (lf 1564843) (lf 138005219573878) (lf 1564843) (lf 1564843)) (node (lf 1925349) (lf 101165136740374) (lf 1925349) (lf 1925349)) (lf 2072701)) (node (node (lf 963870386419851410) (lf 7822338316140471222316) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 117111478853765) (lf 140753864188020) (lf 117111478853765) (lf 117111478853765)) (node (lf 136905372803303) (lf 1044953871946678310) (lf 136905372803303) (lf 136905372803303)) (lf 3408159)) (node (node (lf 128105521160359) (lf 138004682096667) (lf 128105521160359) (lf 128105521160359)) (node (lf 1513271052884082760) (lf 1071965570347876360) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1080995317913796782) (lf 130856380121168) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3309923)) (node (node (lf 64324987297813) (lf 1044920335634071572) (lf 64324987297813) (lf 64324987297813)) (node (lf 1117015867454554312) (lf 747678904554258446) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 66528440148023) (lf 100067101294636))) (node (node (node (lf 108862792450183) (lf 9371864810638310735902) (lf 108862792450183) (lf 108862792450183)) (node (lf 12953559221) (lf 118760544624710) (lf 12953559221) (lf 12953559221)) (node (lf 6778560549) (lf 9076861016248450646038) (lf 6778560549) (lf 6778560549)) (lf 9445881521099733975230)) (node (node (lf 999903581552459926) (lf 131953475846196) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 127007083520135) (lf 12348145672) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040960235) (lf 14497022032) (lf 16040960235) (lf 16040960235)) (lf 3359023)) (node (node (lf 1053937981860438154) (lf 10402529288) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12544308438262509879316) (lf 1108015258624950280) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141303419347177) (lf 1099008065946943596) (lf 141303419347177) (lf 141303419347177)) (lf 3178869)) (node (node (lf 6936804533563976614036) (lf 1130494776941264932) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056415) (lf 91264834125838) (lf 2056415) (lf 2056415)) (lf 140204310421687) (lf 112162266251316))) (node (node (node (lf 1215997189164187654) (lf 9150449844055423057960) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12953575607) (lf 138004682096720) (lf 12953575607) (lf 12953575607)) (node (lf 7047274535) (lf 972886382169604132) (lf 7047274535) (lf 7047274535)) (lf 141304224686273)) (node (node (lf 125906229436549) (lf 112163608428616) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874249) (lf 90165322481672) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104396091627) (lf 140753059119208) (lf 139104396091627) (lf 139104396091627)) (lf 3522881)) (node (node (lf 11142328850567594852366) (lf 137998641561612) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761367) (lf 891802890870751244) (lf 1761367) (lf 1761367)) (lf 68727597867093) (lf 3539325)) (node (node (lf 101717107859607) (lf 140748495478820) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305037) (lf 135247849717774) (lf 15101305037) (lf 15101305037)) (lf 206716307144808) (lf 1572928)))) (node (node (node (node (lf 1089541) (lf 2064508) (lf 1089541) (lf 1089541)) (node (lf 1116998273120780456) (lf 138001998348358) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 193520556818512) (lf 8560172037099036901396) (lf 193520556818512) (lf 193520556818512)) (lf 9445854497302812360888)) (node (node (lf 5838725143) (lf 139649252048936) (lf 5838725143) (lf 5838725143)) (node (lf 17248559289) (lf 140754334580840) (lf 17248559289) (lf 17248559289)) (node (lf 66527500738633) (lf 891813892429758502) (lf 66527500738633) (lf 66527500738633)) (lf 3227913)) (node (node (lf 1035927981531652230) (lf 9372062994310682837068) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130306960629957) (lf 130854232637448) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856929839) (lf 140750776565830) (lf 62129856929839) (lf 62129856929839)) (lf 3424599)) (node (node (lf 1080969475363537064) (lf 138001863180302) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 136903762043093) (lf 14496169996) (lf 136903762043093) (lf 136903762043093)) (lf 9298276040563618513108) (lf 139648580960286))) (node (node (node (lf 1543577607) (lf 7084333437505344225310) (lf 1543577607) (lf 1543577607)) (node (lf 1466523) (lf 107762542051396) (lf 1466523) (lf 1466523)) (node (lf 1990891) (lf 140749837615126) (lf 1990891) (lf 1990891)) (lf 141304224653501)) (node (node (lf 1543675913) (lf 7896026214343152943150) (lf 1543675913) (lf 1543675913)) (node (lf 1026937276964864197) (lf 939622408) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 136904835899593) (lf 8781695105466144456742) (lf 136904835899593) (lf 136904835899593)) (lf 3195173)) (node (node (lf 15637881001) (lf 10401988616) (lf 15637881001) (lf 15637881001)) (node (lf 5839167571) (lf 127550328799240) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 1062977062656868432) (lf 1974385) (lf 1974385)) (lf 3228009)) (node (node (lf 134702591025331) (lf 1130537656821645332) (lf 134702591025331) (lf 134702591025331)) (node (lf 761883) (lf 747687700647411726) (lf 761883) (lf 761883)) (lf 69826975031351) (lf 116559775957036))) (node (node (node (lf 9740205152082650513412) (lf 8855392005370522796062) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16980091053) (lf 1062958374113345606) (lf 16980091053) (lf 16980091053)) (node (lf 15638241445) (lf 972868789983297572) (lf 15638241445) (lf 15638241445)) (lf 141304359002353)) (node (node (lf 15033958558) (lf 117659958689846) (lf 15033958558) (lf 15033958558)) (node (lf 1035945575462789254) (lf 14495629320) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9224444023324234301610) (lf 134152767570000) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3522869)) (node (node (lf 11611234469) (lf 127553751547912) (lf 11611234469) (lf 11611234469)) (node (lf 134704738771141) (lf 90162369511436) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153054011731837160) (lf 1108016364713328750) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3277175)) (node (node (lf 9002857884217955877012) (lf 1130512369127571492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728667) (lf 1098969576328445966) (lf 1728667) (lf 1728667)) (lf 140204310192311) (lf 131953475846196))) (node (node (node (lf 14161191059) (lf 7822320299542938452008) (lf 14161191059) (lf 14161191059)) (node (lf 12819292319) (lf 17181925456) (lf 12819292319) (lf 12819292319)) (node (lf 7986798663) (lf 1153030367264423972) (lf 7986798663) (lf 7986798663)) (lf 9482770506747171569856)) (node (node (lf 1026919682362613892) (lf 116561655005256) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 128107668906181) (lf 1071946878649925640) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104396091621) (lf 140753864425588) (lf 139104396091621) (lf 139104396091621)) (lf 3293509)) (node (node (lf 16040452263) (lf 16845832204) (lf 16040452263) (lf 16040452263)) (node (lf 135804250415315) (lf 1071946878649925644) (lf 135804250415315) (lf 135804250415315)) (lf 112434528969722038816768052) (lf 3441023)) (node (node (lf 7010591510958326464662) (lf 1130511269750145062) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353229) (lf 17181638670) (lf 16980353229) (lf 16980353229)) (lf 141303956300009) (lf 136352327729216)))) (node (node (node (node (lf 4630585349) (lf 131955623329876) (lf 4630585349) (lf 4630585349)) (node (lf 417835) (lf 16846094520) (lf 417835) (lf 417835)) (node (lf 15101305049) (lf 1044953870738718740) (lf 15101305049) (lf 15101305049)) (lf 9445854496202495295672)) (node (node (lf 118208171532435) (lf 9298239969427482083368) (lf 118208171532435) (lf 118208171532435)) (node (lf 46734412161093) (lf 1108015261108060268) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129453998121) (lf 9002893904764476096550) (lf 62129453998121) (lf 62129453998121)) (lf 3195149)) (node (node (lf 57727112241161) (lf 139652339056726) (lf 57727112241161) (lf 57727112241161)) (node (lf 129757137707210) (lf 118760409694216) (lf 129757137707210) (lf 129757137707210)) (node (lf 13503521126143666995246) (lf 8707908146763358076998) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3375457)) (node (node (lf 12148170899) (lf 138004682096654) (lf 12148170899) (lf 12148170899)) (node (lf 123709622493385) (lf 129756868476940) (lf 123709622493385) (lf 123709622493385)) (lf 9298262528114529304756) (lf 112161460944936))) (node (node (node (lf 2617368583) (lf 9297942726354516951070) (lf 2617368583) (lf 2617368583)) (node (lf 2056347) (lf 1062957274601717828) (lf 2056347) (lf 2056347)) (node (lf 7852597349) (lf 1062931982679932950) (lf 7852597349) (lf 7852597349)) (lf 9445872513899808129212)) (node (node (lf 253979) (lf 9371846805035894243374) (lf 253979) (lf 253979)) (node (lf 1026937276964839556) (lf 12348129288) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9150666052579048063176) (lf 9076897053841562697766) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162407)) (node (node (lf 7181017131) (lf 91269867290632) (lf 7181017131) (lf 7181017131)) (node (lf 14295916691) (lf 127557845188616) (lf 14295916691) (lf 14295916691)) (node (lf 62129722695761) (lf 140753058463824) (lf 62129722695761) (lf 62129722695761)) (lf 3195245)) (node (node (lf 103916265447573) (lf 138001058545686) (lf 103916265447573) (lf 103916265447573)) (node (lf 104576584825608356753915930) (lf 90165322481678) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 136905775538359) (lf 105564793733166))) (node (node (node (lf 1206988890263601156) (lf 6420241649148895789096) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 4362592287) (lf 1130538759688732742) (lf 4362592287) (lf 4362592287)) (node (lf 16443547845) (lf 891813892295540772) (lf 16443547845) (lf 16443547845)) (lf 141304358969569)) (node (node (lf 10773348927599370633253) (lf 9298276005921082507318) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 57729259987013) (lf 882786895388639240) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129722712109) (lf 130856380727406) (lf 62129722712109) (lf 62129722712109)) (lf 3391803)) (node (node (lf 15906218149) (lf 130852286480392) (lf 15906218149) (lf 15906218149)) (node (lf 121510330671253) (lf 14495629324) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662547) (lf 9076861061328427384936) (lf 16443662547) (lf 16443662547)) (lf 3449251)) (node (node (lf 65425170161703) (lf 1044925283906158628) (lf 65425170161703) (lf 65425170161703)) (node (lf 1810525) (lf 891820483057057806) (lf 1810525) (lf 1810525)) (lf 9372063017957968232630) (lf 105565330604086))) (node (node (node (lf 5704687637) (lf 9371846801737359360040) (lf 5704687637) (lf 5704687637)) (node (lf 17114325151) (lf 138004548747372) (lf 17114325151) (lf 17114325151)) (node (lf 16577798375) (lf 1071946878650286116) (lf 16577798375) (lf 16577798375)) (lf 3162371)) (node (node (lf 56628540203047) (lf 138551887888456) (lf 56628540203047) (lf 56628540203047)) (node (lf 127557845983428) (lf 91264834125832) (lf 127557845983428) (lf 127557845983428)) (node (lf 132507057627309) (lf 118760409792580) (lf 132507057627309) (lf 132507057627309)) (lf 3227975)) (node (node (lf 1433773) (lf 16846094348) (lf 1433773) (lf 1433773)) (node (lf 119311441649815) (lf 118758396182540) (lf 119311441649815) (lf 119311441649815)) (lf 139104664576213) (lf 94568603549726)) (node (node (lf 9076653869361651826838) (lf 138003206160422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338079) (lf 1108015258624950286) (lf 6510338079) (lf 6510338079)) (lf 136905775325369) (lf 136352864600136))))) (node (node (node (node (node (lf 1161938600137375748) (lf 138552156323916) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 136902151184567) (lf 1130534359494672422) (lf 136902151184567) (lf 136902151184567)) (node (lf 17114603743) (lf 7231871355800711905300) (lf 17114603743) (lf 17114603743)) (lf 136905641238713)) (node (node (lf 116560313360530) (lf 9150503887250951602216) (lf 116560313360530) (lf 116560313360530)) (node (lf 175926223028284) (lf 1062977065811017832) (lf 175926223028284) (lf 175926223028284)) (node (lf 16040911015) (lf 1071975469576732708) (lf 16040911015) (lf 16040911015)) (lf 3318163)) (node (node (lf 100617059360903) (lf 131955086458956) (lf 100617059360903) (lf 100617059360903)) (node (lf 1679437) (lf 1098969576328445960) (lf 1679437) (lf 1679437)) (node (lf 9298240007368016167116) (lf 140751985475652) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3211601)) (node (node (lf 16174653609) (lf 138005084798988) (lf 16174653609) (lf 16174653609)) (node (lf 8191327264458147414166) (lf 127555697704972) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 139104933028021) (lf 112160789856286))) (node (node (node (lf 4630814725) (lf 138552827412566) (lf 4630814725) (lf 4630814725)) (node (lf 1548443) (lf 130854233006190) (lf 1548443) (lf 1548443)) (node (lf 942181) (lf 9076861015148939018260) (lf 942181) (lf 942181)) (lf 2089211)) (node (node (lf 118209782145159) (lf 9298059827641410191404) (lf 118209782145159) (lf 118209782145159)) (node (lf 125907840344261) (lf 1130538762373087342) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807751456828358694338600) (lf 1044926379995037734) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3244303)) (node (node (lf 128104447402149) (lf 9372062998708729348180) (lf 128104447402149) (lf 128104447402149)) (node (lf 62128917192777) (lf 118760543928328) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773452463) (lf 1153052359779008582) (lf 140203773452463) (lf 140203773452463)) (lf 3539297)) (node (node (lf 1482805) (lf 85222083919892) (lf 1482805) (lf 1482805)) (node (lf 1117015867454570708) (lf 1108015258624950284) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 66528440377399) (lf 136350717116456))) (node (node (node (lf 11208417415) (lf 7822239229252087496734) (lf 11208417415) (lf 11208417415)) (node (lf 4094074925) (lf 140750642962500) (lf 4094074925) (lf 4094074925)) (node (lf 7315693605) (lf 140751985098774) (lf 7315693605) (lf 7315693605)) (lf 141304358887615)) (node (node (lf 10551960982613777399830) (lf 138550143057966) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1468229559387742214) (lf 17179967496) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 9150666052578913616040) (lf 1044943977549987910) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3326247)) (node (node (lf 11745452171) (lf 138001863180296) (lf 11745452171) (lf 11745452171)) (node (lf 1744981) (lf 1071984262045827080) (lf 1744981) (lf 1744981)) (node (lf 141303419363561) (lf 1071984269159415912) (lf 141303419363561) (lf 141303419363561)) (lf 3342703)) (node (node (lf 103915996881045) (lf 1130533258909286422) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810587) (lf 140748494503950) (lf 1810587) (lf 1810587)) (lf 136905775440055) (lf 138550143057966))) (node (node (node (lf 25840603750411) (lf 7379517376979811090472) (lf 25840603750411) (lf 25840603750411)) (node (lf 4228243487) (lf 138004279394384) (lf 4228243487) (lf 4228243487)) (node (lf 7449944167) (lf 882795692287361060) (lf 7449944167) (lf 7449944167)) (lf 141304224751841)) (node (node (lf 125906229469349) (lf 131954281152576) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874309) (lf 747687700647411720) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129722466349) (lf 1071984267011932264) (lf 62129722466349) (lf 62129722466349)) (lf 3440961)) (node (node (lf 61026049810471) (lf 17181925384) (lf 61026049810471) (lf 61026049810471)) (node (lf 9002984002601856041108) (lf 1044917583901540364) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9224480056519836713138) (lf 9076897092324469669996) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3416479)) (node (node (lf 101717107957911) (lf 1130534359360454692) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369941) (lf 140750776483854) (lf 8389369941) (lf 8389369941)) (lf 66528440393833) (lf 139650191573046)))) (node (node (node (node (lf 1204359) (lf 1835104) (lf 1204359) (lf 1204359)) (node (lf 864792845495992488) (lf 140754334040102) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1843297) (lf 1071957876316946452) (lf 1843297) (lf 1843297)) (lf 141303956054201)) (node (node (lf 2080563219) (lf 131952670539816) (lf 2080563219) (lf 2080563219)) (node (lf 12953575609) (lf 1130537662458789992) (lf 12953575609) (lf 12953575609)) (node (lf 1908841) (lf 1153049058962374692) (lf 1908841) (lf 1908841)) (lf 3383707)) (node (node (lf 1035927981531660455) (lf 9298113888429124780108) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 59928820162573) (lf 14497021960) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298226494919463764140) (lf 118760544010310) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3424597)) (node (node (lf 1581225) (lf 137999849668622) (lf 1581225) (lf 1581225)) (node (lf 9076798001593970114710) (lf 108857020432396) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139104664461525) (lf 131951999451166))) (node (node (node (lf 107763146588293) (lf 139654620758136) (lf 107763146588293) (lf 107763146588293)) (node (lf 1564827) (lf 17181376667) (lf 1564827) (lf 1564827)) (node (lf 1990885) (lf 118759605059606) (lf 1990885) (lf 1990885)) (lf 14020088513050675216444)) (node (node (lf 963870385950048390) (lf 9150503889449974857772) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 125908377247941) (lf 140754334679156) (lf 125908377247941) (lf 125908377247941)) (node (lf 132506789404873) (lf 1071975469710950438) (lf 132506789404873) (lf 132506789404873)) (lf 3440927)) (node (node (lf 12416524453) (lf 138005084799003) (lf 12416524453) (lf 12416524453)) (node (lf 1513271053890756680) (lf 1098987168514752520) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1144046262788374702) (lf 134154915053648) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3342691)) (node (node (lf 11363716799950764785684) (lf 1130531059751780372) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 778333) (lf 82468740972558) (lf 778333) (lf 778333)) (lf 69826975260759) (lf 105564659515436))) (node (node (node (lf 2751537159) (lf 117658348077086) (lf 2751537159) (lf 2751537159)) (node (lf 16980123837) (lf 138003206422598) (lf 16980123837) (lf 16980123837)) (node (lf 15906709733) (lf 828753601907441700) (lf 15906709733) (lf 15906709733)) (lf 9445881521099197104318)) (node (node (lf 1581215) (lf 9298059833138968330294) (lf 1581215) (lf 1581215)) (node (lf 126458200129735) (lf 107756703039496) (lf 126458200129735) (lf 126458200129735)) (node (lf 15906726091) (lf 127555697705040) (lf 15906726091) (lf 15906726091)) (lf 3457327)) (node (node (lf 1417261) (lf 16844980232) (lf 1417261) (lf 1417261)) (node (lf 119311307530437) (lf 140753326931976) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175177961) (lf 1108015265201700972) (lf 16175177961) (lf 16175177961)) (lf 3277173)) (node (node (lf 9002857885867424759972) (lf 101166076878884) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1826971) (lf 118758396182542) (lf 1826971) (lf 1826971)) (lf 135805995245751) (lf 1474612))) (node (node (node (lf 1215997190170861574) (lf 9371810772940340330536) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 12953575599) (lf 138005084799056) (lf 12953575599) (lf 12953575599)) (node (lf 7986864231) (lf 8560181053094384680996) (lf 7986864231) (lf 7986864231)) (lf 141303956250849)) (node (node (lf 810742502202318980) (lf 8855355999663247949896) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 119310502125765) (lf 118758261948424) (lf 119310502125765) (lf 119310502125765)) (node (lf 139104127639757) (lf 1071986466035187820) (lf 139104127639757) (lf 139104127639757)) (lf 3178821)) (node (node (lf 11745452199) (lf 90170355646476) (lf 11745452199) (lf 11745452199)) (node (lf 65426780905495) (lf 90165322481676) (lf 65426780905495) (lf 65426780905495)) (lf 68727597867061) (lf 3359103)) (node (node (lf 135802102669479) (lf 140754334023716) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980386013) (lf 17180524558) (lf 16980386013) (lf 16980386013)) (lf 136905775554793) (lf 116561118134336)))) (node (node (node (node (lf 872488965) (lf 2080894) (lf 872488965) (lf 872488965)) (node (lf 1116998273120764072) (lf 12349300816) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 193520556802128) (lf 118757188567060) (lf 193520556802128) (lf 193520556802128)) (lf 9445854497302812229816)) (node (node (lf 5838921751) (lf 8855392010868080934952) (lf 5838921751) (lf 5838921751)) (node (lf 17248559289) (lf 1071986464089030764) (lf 17248559289) (lf 17248559289)) (node (lf 57731139051561) (lf 118759605190694) (lf 57731139051561) (lf 57731139051561)) (lf 3293449)) (node (node (lf 1384489) (lf 136353669906516) (lf 1384489) (lf 1384489)) (node (lf 1062970472097464516) (lf 17181376520) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826572574823) (lf 1044953874094161990) (lf 69826572574823) (lf 69826572574823)) (lf 3490135)) (node (node (lf 1466419) (lf 127553751547918) (lf 1466419) (lf 1466419)) (node (lf 123709622509769) (lf 127550328799244) (lf 123709622509769) (lf 123709622509769)) (lf 9298276040563618513076) (lf 98967321215016))) (node (node (node (lf 2617319431) (lf 7527055295275178770462) (lf 2617319431) (lf 2617319431)) (node (lf 2056371) (lf 138001863278660) (lf 2056371) (lf 2056371)) (node (lf 133056612319460) (lf 8560172038198548529174) (lf 133056612319460) (lf 133056612319460)) (lf 9445872513900345131228)) (node (node (lf 18790662164) (lf 105564793733166) (lf 18790662164) (lf 18790662164)) (node (lf 954875284611965060) (lf 81365202731016) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 136904835899561) (lf 1153049059096592422) (lf 136904835899561) (lf 136904835899561)) (lf 3227941)) (node (node (lf 1044936279962468516) (lf 16844439560) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7718232147) (lf 130849266335752) (lf 7718232147) (lf 7718232147)) (node (lf 62129856946281) (lf 1071984262045827152) (lf 62129856946281) (lf 62129856946281)) (lf 3260777)) (node (node (lf 99517816152213) (lf 1130538756333289492) (lf 99517816152213) (lf 99517816152213)) (node (lf 778323) (lf 101166075904014) (lf 778323) (lf 778323)) (lf 113038991888536552793096246) (lf 131952938975276))) (node (node (node (lf 1006739467) (lf 9298113863140357341214) (lf 1006739467) (lf 1006739467)) (node (lf 1564735) (lf 1130533262130511942) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 8707610890496253411364) (lf 16443613413) (lf 16443613413)) (lf 141304359002337)) (node (node (lf 1351717) (lf 131953610063926) (lf 1351717) (lf 1351717)) (node (lf 126458200121478) (lf 127550328258568) (lf 126458200121478) (lf 126458200121478)) (node (lf 1941613) (lf 17181376592) (lf 1941613) (lf 1941613)) (lf 3359031)) (node (node (lf 15906218155) (lf 138004279394312) (lf 15906218155) (lf 15906218155)) (node (lf 119311307415701) (lf 91262015356940) (lf 119311307415701) (lf 119311307415701)) (node (lf 1990771) (lf 140753462034542) (lf 1990771) (lf 1990771)) (lf 3309943)) (node (node (lf 9002857885867424645268) (lf 90170356006948) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056395) (lf 1107976775717404686) (lf 2056395) (lf 2056395)) (lf 135805189939383) (lf 136351522422836))) (node (node (node (lf 14161207443) (lf 7896107275837910876200) (lf 14161207443) (lf 14161207443)) (node (lf 17114325175) (lf 127557845606504) (lf 17114325175) (lf 17114325175)) (node (lf 7986798631) (lf 118758262308900) (lf 7986798631) (lf 7986798631)) (lf 9482770506746634698944)) (node (node (lf 1026919682631049348) (lf 117661166649416) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 118760746303684) (lf 140748494503944) (lf 118760746303684) (lf 118760746303684)) (node (lf 132507057823949) (lf 140753998643318) (lf 132507057823949) (lf 132507057823949)) (lf 3342661)) (node (node (lf 131403384971431) (lf 138001863180300) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311441748119) (lf 140748494503948) (lf 119311441748119) (lf 119311441748119)) (lf 139104933028083) (lf 3506559)) (node (node (lf 9076653869361651925158) (lf 1130512369261789222) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 1071984262045827086) (lf 1826911) (lf 1826911)) (lf 141303956299961) (lf 138551351017536)))) (node (node (node (node (lf 2483134469) (lf 136353669906516) (lf 2483134469) (lf 2483134469)) (node (lf 94905178124558540946620442) (lf 127555698122856) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17248821469) (lf 1071975468502990868) (lf 17248821469) (lf 17248821469)) (lf 2056315)) (node (node (lf 118209782145171) (lf 9298275998224501112872) (lf 118209782145171) (lf 118209782145171)) (node (lf 11953868503918762827780) (lf 1130538762238869612) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 66527500509225) (lf 891803991053746214) (lf 66527500509225) (lf 66527500509225)) (lf 3244301)) (node (node (lf 57727112224777) (lf 136355548954736) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062970472097464516) (lf 1044942872669356040) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203907735787) (lf 8781695123058330501190) (lf 140203907735787) (lf 140203907735787)) (lf 3408225)) (node (node (lf 16308936883) (lf 17181138958) (lf 16308936883) (lf 16308936883)) (node (lf 136904298930389) (lf 130856380121100) (lf 136904298930389) (lf 136904298930389)) (lf 9298276040562678857908) (lf 1376296))) (node (node (node (lf 4764852231) (lf 9371729702649489375262) (lf 4764852231) (lf 4764852231)) (node (lf 9224227824150015983770) (lf 1130533261996294212) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047258181) (lf 1098960780235767830) (lf 7047258181) (lf 7047258181)) (lf 9335178535360133824700)) (node (node (lf 1302683) (lf 112161863598126) (lf 1302683) (lf 1302683)) (node (lf 1630279) (lf 108856348868616) (lf 1630279) (lf 1630279)) (node (lf 9150666052579048063144) (lf 107764488208452) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3211559)) (node (node (lf 7181033515) (lf 137999849668616) (lf 7181033515) (lf 7181033515)) (node (lf 16309215443) (lf 129756868476936) (lf 16309215443) (lf 16309215443)) (node (lf 1657386792662171728) (lf 1108015258624950352) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3244397)) (node (node (lf 134702859493557) (lf 85222218137622) (lf 134702859493557) (lf 134702859493557)) (node (lf 1827037) (lf 118758261948430) (lf 1827037) (lf 1827037)) (lf 140204444672231) (lf 1425454))) (node (node (node (lf 1207006482449645572) (lf 9150359772062875484200) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 8523358271) (lf 140754334302278) (lf 8523358271) (lf 8523358271)) (node (lf 16443547813) (lf 101166076264484) (lf 16443547813) (lf 16443547813)) (lf 141304358969537)) (node (node (lf 10773348923201055662084) (lf 9372080996614564446262) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 40136939708425) (lf 118757188075528) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792478765) (lf 134154915610740) (lf 68726792478765) (lf 68726792478765)) (lf 3473723)) (node (node (lf 15906349229) (lf 138004682096648) (lf 15906349229) (lf 15906349229)) (node (lf 134704470204565) (lf 127550328258572) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662515) (lf 9076870068527682142312) (lf 16443662515) (lf 16443662515)) (lf 3539321)) (node (node (lf 65424633159703) (lf 1130531060825522212) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321749) (lf 107757508788238) (lf 6510321749) (lf 6510321749)) (lf 9150697582724241866934) (lf 109963377180726))) (node (node (node (lf 117110136283283) (lf 112161460944936) (lf 117110136283283) (lf 117110136283283)) (node (lf 9371810785588483047582) (lf 130856380489838) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15638257863) (lf 1098968476817162276) (lf 15638257863) (lf 15638257863)) (lf 3187075)) (node (node (lf 10846928735012546469894) (lf 139651399532616) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1486246156249423882) (lf 118758396182536) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 139104127590605) (lf 1044942872669454404) (lf 139104127590605) (lf 139104127590605)) (lf 3293511)) (node (node (lf 1433769) (lf 138004279394316) (lf 1433769) (lf 1433769)) (node (lf 135804250415255) (lf 1044926379994693644) (lf 135804250415255) (lf 135804250415255)) (lf 139104664576181) (lf 95668115193886)) (node (node (lf 9076653868811560468630) (lf 1044926383417786406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523604055) (lf 1108016358136594446) (lf 8523604055) (lf 8523604055)) (lf 141303956283625) (lf 1671244))))))
set_option maxRecDepth 524288 in
private def p22789 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x317a74ccc79090216cc2278e9918bd3a7609a84be9d3711e470b4e99825a3a5625f854d190516ce63c8e950b653a5e150831116dd3a567468c769d2718346414e91829208fa747c2f105a5387670e86f09d1b11fc17982d28b6731ec63c8c6b0b6631da741c02b1d053a2623c81029cf712046ea45b380723a0402a86990dc21c042d98c531cf632047278e8918553a2e3058c829d1312046ea8c5e9d0f39a4742c34706ae0a8c6334e7b8b66314c73d81ef18bd39ee240812b022516ce01c8e8100aa1a5c38d86c50d321b8438084791cf632047278103185607642d94e81802a007400c8e848b67320423c89d90d261a6434b87630dc21c6c39587010d8a0b14081810106da16cc0b280ad085213242658c7d08f614b4299854704fa10343264e7b88f200e42fc8e8118563a1c34b8e7b0e36076436281029d0f015405a8015003a3a166018c6706ae114c741c2f505753a0623c837f18be07c40578073180639fe00c8e169cf711f423c86930d321a5c73d87630dc21c6c2a4872b0e021b1463e8e7f0996155c2144e7f88f2040c16281d906da177a73dc4790d261a6434b87630dc21c6c39587010d8a0b14080836d02ca39ec2ef4e7d8dfe39ac0804e7b886a155c2968429099631f273cc175022139de21083aa9ceb1174739c355057539a673483a69ce339a41d54e6f8012003c1ac81c5011139b614982149cd71c6c3624e698842320a718c4830c8a38c421a852a9ccf394402a4e658876129a731c4a71cc338143984e5f8c6639762848e5b886a16521c6c64519050e2e1c583c9071936b60258dac9cb30ce41c44e578ab6117421b4e5583be0102729c2d905de129c21f8c669ca3006c00b8b6e9c9f11d41b782c483fb1c6c34b41fb83f608ac0fe4e4d8076015c0034e4b8a5a14cc32d864c8d831b04724c7530d4d391e1be82d49c8b002c00480a88be70024055404188da010408141d78ab617cc2ef41d383ae088c0e94d9580963652721c37b059d02c61e283bf04ee1932056c0b1001e02b22cfc5c306b5166612e83fd1be9020e03980828a23167c21785988a1b1444216850c9c830fb41904e3f88d6129a71ec46101ed0d4e1a983da9c7711742cb4e3984e607d2669cccf19a614dc6684e378dc21cea71ac4590da538ce00f815101bd178631386250ce917762ee84330bc1045624581148eeb0fac1f682bc8ebb078c3ba86d98eba1b62718c4830c8a176a717c1f1070d38b619d85669c57050c0094e178072385a714c47905851d3e02282c48d731ae43a2874e9c4f066c11f4e2580560212711c487086d388635e869086ef01dc1bb83449c3f015435ac6b51c3b1d8c3494e1b8d7a1cc2385c71b0e15386670287049c2f0b0c70ac0550df21d843484e1385da0b844a5470f8eba1c3a2b0c4370c5215841ed4e11803e11040714e0f85ea12f2706c47b097d382e10f86e30ee21b6a704c39d0cf51d6e12d82868d171a2c3ad4e078d6638163b086f89c070f1c1ec83188abb18a42ae4e01887e0b9c1504dff8d3e1ada6fec157047d15762ae83da9bf7164c31d4df980e602126fbc40d04fa193a6facdeb082137ce1f882a5063137c631384090baa19326f7c0bd04c6024c0634dc384b6370a2bec58f0afa10da6f6c24b09d218c26f5c2891bd31c8c39286ea9bcf09c4327471586e21c54357463d87ea18f26f2c6250c7618f42ad8457086d021e043800b0115378e01582b68d07001c34186809bb701246ed4de18c4e16e432683c90acd377e20986431bbb35b438e46a98eba1aa26edc38309120b5a6ecc27b0ca1375e22982b49bab07b409681129ba7110406f4dd18252373e0f6811286b709dc325435186a20d6c1ed4dcd890204ac08844278b6e109c2534dcb88a212fa6e4c3f10639371e2c686189b8b066c0fb4dc3848a0a226e0c073015d194631386509b7f00b40094dbd86720f6a3a8c459062a0af23a1c7610e851a1e34387509b7736d43994db988c200b415c4db78e361bd26dac7630d6936ce0d3821082e711fc169405b8186016a0b7c17302de08fa6d3cd8d05451aae6d386aa9b6313342944daf8c4e0454243848b0ca136b624682d29b57122c0894da980e602a26d3c7710e39369621a85969b470fc41b14da19b22104a6cfc48d05ad367619c83688d3f1d4c34f473f8ea61cfa36ac3ed06311a3634686d49b370fbc1298d998c4a18f26cbc7630de1365624681129b271cfc3a986f28e271dc438946cb8ece1b2a6c8c7650e3d1c5e39287168e2b1a2c38a4d8f8dea1c6c35d44bb89760bf220bc429082e1bba325c6270c95363637887630e651d262b782490c5d1b4e26685088a7f1d2429f44c78da61d743b444c5898a10ac2634d8b886610d42944d89885610b4294476f8906176a3a4c76f0ee21d226c3c1ff046605e26c2c62504aa141431f4d839af20a12453c2450486229a6c0c6e50da31d9c3684d7f81d2058a6bec48500920b4a6bdc19b02830504128823e9af31d94372468f8d1e1c4c1b84d7788ba0aea6bac6b30d7b1d8435e453185160862297c52f086214c2394c2850ddb1a34376467f8cfe1ca421446cf8e961b3a366c7710d991d963b387649ae71b8c6b8c7710d5535be3bb86b18e4a1ac26b6c7710edd105e3b08728851b0a24145c76f0ee21b8a10cc28d04320a2a20ac301062d0ebe20b83af0829) (q (ReplayFast.packedGroup 6 0x132464084690d2e3afa362c16902011a5e02480911b8207640f68c5302061b1c370873b094e394c21e8e8d18fe18241d444db83ae2bb404885e5099232042f38c8318fe3b0c75f44c983ae3b2c1c68c2b0092317c57681f11b823afa0ebcecb071a30ac0248c5f15da024434986990d2e397c3b186e10e36314c39586f10e761b14236810303b237040578c03001600640eb8c810992129c7298439087a10fc63f8e7318cd132604885a70bce320c63f84c918ce0bbc73a44c9812210fc1508429094a0c1c264853509b631ec22b8ea883af01246e08c030122122474981d705de31fc633843d06920a8a1c6cc5f1d96024475d8c5308da0e346408e550d8e1b8439d86f5094e394c21e843f18fe319c734c6091d011bd61c68c8115da02442f285e7190631fc05a8ec318050e3675d8c5315da317c76580b5180612242fe809108da39c41778c67087e00741c68eb91cd10e362fe809108da3a1c37a871b0e5a1b14080804103b217742ef838d0aae31f428a84289d0f17f47434ebb95da317c76589d913ae012c246812905aa365408882ef016a07bc0f2816f18ce300c640801d1d7606f40434e5f8d321b8439d86930ec61bc462f8ecb15da02444ec89d70096123409482d51b2a044417781ef03ca05d40b78c67190231f421f801d054611a425283471ca614d429b85e50bce31ec6418c7f08ae057c72f4ebf9d7e300a767c12903da0852766ceb702d239f2765cc6b15da00e47658e678dc21a647334ecb812211ac38082c2822b011c0f981148eb305d475b8c7c884f1cec3ac84269d9302442f38c7f1906071414b82169d8f00dc01a8c5318563b160f68d949d870d6421083a69d4b122c7524ec1899a19142944ebf8032015275ec7390e361a5c02a4d9f8096367a75dc09108d20b641ac8e8518fe1bd42f3871b0e72394a75cc091068e0d5c7468c67094a00746d34eb59b1a38fa754c6330a0d38de34c8e370949391e0248e469d2701241c182d49d170fc41b24ddf87f6377a63cc54909811cf63b1873c812331dc0488e8b18f11be622483490ae902460488c5e8d471d84351409198f2024416c86f89d07300c05a8c2a9d030d541d447478a3a1b1c37087468db7114c1ab8e828b671dc436d821e812331e40488c5f1d26317c63b82f30df109be23f85b2812331e462f8e93012231da096c431097d024663c8aed1d02024462f812d18a631ac23c8ea9026a2ef4018800913b2275c1498217042a066c0ec81eb04de06f411f8eb5020a1afc3b186f11d0a37e275acc7902ca05a463e847b0a92134c296426f88f2300c75a81050d7e1b1c3b186e10de21c0475b8c7d08f6152425f843908a6319c13782a29d6b05940b48c7d08f6152425f819508a209440ea4ea9825a0132221c55b0bb109be22984510886319a096caed025a31da0bbceb51d6d04b65de80471856317c096848118d600c4004800f1d02184405a8c0302ee07bc6408e4f0df61d8c3788e85010905de4ec89d70426085408781b3037a09bc0b2823f02ee31f47548eb69d0b3a347424eb788e20b0a1b5c4350a5902460488aec86cf0d9c1e0836a871717241c54eb580da392437e4eb3885a14b2757c47d097d3ab61e883cb07093aae37f8eaf0b6d3a361ab83591d1a319a753c1bd042d3a7e0e283590b353a760f882149d2f06f40d9823e9d2b132c2754e8f8996105a37cc1350df1391e23f82f31c8d39ae0ef8e4f1d12382673586fe8b67114c7534443869231fa048cc7901223a7c2d9811708863a5c2198c77022e317c221854f098a10e417a8c67089231fc64182951c11110e21c89d918f6110c2228c7f18ce3ab42198c7705ea0d54262859b1bae16542a982530c7916ce74f85b29d1b112463f4e6d8b7210da2d9c5b31d3a39b2726c12b1c9939b62128c6b18ee3a0470b45b398f6111463385b308fe3a3a2d9cc6b18f61114633844318fe109463b80391d020bd41aa80550d321b8438082c506da0ea2048cc79012216ca0f3c2f10981024674f8091089e045c0f3847f1d29079e0488e8d18d63a5c218848118a631dc08b8c5f1cda153c26282f518ce3a0464084750072113c4ec89d703b23aac0b28273020a1afc36387630dc21bc438082a11c9e0c1c615850b03ce057c6fe4eab9d56320a758c7630e5610a2757c71b0ead3aae4ec89d7052a065410b815f02ae066c11f8277084219e2704c6331c12165274bc44f022e3a52746c44f022e11f4726c54f097d1a1e34386f48123024463b4dd588fe0bc422984c281233a3474f8c6b007231ec08b8c5f1baa314c0488e6d08f631f423c81d91c521bfc38d86c5020a05a45de46f99d561312048c11718ee39b463d8e811baa314c23c803903b202446408ead085a114c2288c6718fe156472686f50e361cb43628429020a132c37c4e4d9d2e31ea37ccc7d02ca152429640919d0211e401c81f118562dbc756845318ce0c4415086ef0ec219f437c82c5012239345de4ead897e3aae2a98c829bab00e42408dd5022630ac0f78c811c9e1bec3b186f118ee3a0405a8c031d0a3a5c63384531d053aa637e87530d4e3a66036805716dd16ce63c85b31d323a7c74ecc5f0a9e11fc2278e9c9d4f0bc425e4ea583de044a74dc01d05453a6674c8e9b18a53a8e266852c9d3731ac7288e9a9d43150423d852c9d3331e474c8e9f9d26) (ReplayFast.packedGroup 6 0x300c37d86fd0d06392434b428f822e115407a80f304a233c40aa8eb5189a2a7c54e81b1047e0a3c0f58d4f0c22085275acb4d016a33c40e08c2680bb2d3400b8117153e2a7408e811f197233c46488eb50096011c6928c4d17fa02d402b8c03184e1bec0e0869d01de053c02e4eb59d3e144421580f501e606c40aa816f047e07a40864ea9809612342888e9f82b606ec07742b985e20ae274cc60d1ad13a4e24681109d1b03d407981bb1d13055411f408981120b0a743c45f01e93a161df83889d0711540794e81889a037c6c782a29cfb118407a4e7b88c203ca73cc0e1192139de16c82ef1a1634fc29d8c7c864311b408e810086370c6c1e183209ceb10fc75a8c669907320c6334d7b8aee10da382c021061a0cb438387051b2e38146bd4e7389160442738c1a116dd39be70c82c29cd70314733c40f01a9398623d844f0a8212fa72fc44f097d39761858e009ca73804726c4ab0659390e4ec8e19065538ce2a48e0c9c5b09dc11f4e298c1208526c5cd8b0bc5383e21d853d09411c2e24282d689531c2c2544e099c320cb26fdc07f00f1319e0108c669bef11241514df1812e0b126f6c3570575379e11081fe800f001c03645ef8c1636aa221c47d0bde110a003ce49000d37461f883631b830f4418c44ab8dbe1bca254c4ab084a12a21afc35f1aed36ae2a984c49b4f1034066405b8606016a6c3c2731b0d361618682a09af70a8421282c299b318141b44c839b1a31f2640cc7d087e00946d34c7f88d60b0a385c70b0e7131f621f84a498f7121416a4c779c320cba635ce09177912f622784bc98cf0c3470047719cfa2762360c06d0d8204023b3c53b02d2230a3b1cc6d05c232123b0c1750ea7121c088474789961d1a3a5c5f50acd144609485108e9311c4766472f889e3932396c6091d3d1c960228e6a8e47179c66c471b8c4237b238cc6251bf51c262298e0e819302f406440c7817a031a320c6230c811c0e31087488c5f188431746318c4218c2321c6230c851b8639287228d131b8434446998dc21a6217fc71b05fd1bfe38d86fe8d431c6c35046c98e961b22342c7670d090ef63b883bc8daf1dc436b46df8ea61c2234ec7630d3919f63b0867c88531cbc21446dd8e5a10a21dec71907790bfe38182fe843f1b7c10f46858dba087a003c685000d19f633e80068d131a240034c5f8c66115c72e4c53886a1422615c485059d300e01f8eb6977b01147444b6f8c5238b2576c4471c6527660228e288c7b189431e49d78c4e379a3acc0471ba101e606080788acf18a42b346498c4e1922326c6270c99193e313864e89ab18ac26a463b8c4a18ea31cc6250c7118de3128636819b02fc066463f8c4a18fa045c04701151d5e2448e928eab011c73d474584ee37c239dc6271bed1cde1fa8d848e570ce41c2470d88da024408146f18a6e1282363c48505a51a9e1398d7a8d031b8436345b786060c72213c1e5047d07ce70d84a483af10246ec40919c36129a045c1f31b55022673084a480df2bb40eb811718be01bc01c8ec718d501be63b8aed0122075c62f89d713b2045c08e8c5300de012c246851105223b1461580b5180606f40438217072a0e8416a406f98ee2bb404881d718be02246018c6b08d60b94037836d058a1bfc38d8757023a314c08b82930e1a320404584271cde31fc2ac85b703b2320c3078214884f02246018aed012231ac23582e500de0db416286fd0ea61a9c37f871b0eae2ef421381651d31109e576809103ae317c08b811d18a60a4c3868c81011604440868433085607642db8559190631fc3078e9e8117075c62f81170bca3b22044caed012231ac23582e500de0db416286fd0ea61a9c0eb811d18a6317c08b8427185607b4023810d02ca3a645de406f81222bb463582e503ae04746298c5f022e02240f68047021a1d6437e87530d4e024457681d7023a314c08b804718be07b40868bbd02ca02b4062806e811331dc0488aed03ae04746298681177a00240078c2b084e300c63582e508d6317c08b89d913ae39bc63f843d00a20a4c3868c811c9e179c37d86ff0ec61c6c378869d0e723a142508089011614d40d9816f032a2dbc0a7805700b91c360f785fd04291bd60f786c38916043a340cc2b01222bb40eb811d18a6045c62f8c6b05ca3a946408e4f0df61d8c02886810dfa1d4c3538b6f177a015c0038697811e01aa288c113022207940b7408b837a022a213c0b515d9075e576809103ae0bac6338c7705ca31ac16c8c5f0a220d5c01582bb087210ac22c845d18f631fc167836d06f60df46408c2b08d2109c2f385590b6e1d543a286c30e6e01042518c530a6e04a40258e7918f9144662f8aed0122075c63b82e518d60b64288837d1906183c73b45119d062bb226dc4891c850e3602582d286bb1d9c38641d783ae31da1acc1291d890d4e1ae835283af2bb40488ecb03ae0db41bd837d190230ac01a8c5f06b2109c733838c884f07640ef8c53025236521acc09115da075c765837b19020df46158c5f13b2275c2f285e7190631fc2138c531caa1afc3b186f1016a300c2108359038a0eb428882ef0c66319c63d8b6f1ca210fc264c3110541109e14a804b091a04a46ca811103ca05bc0df8216871b11a421341d79d962bb462f81d7006e3b1c0948c5283af317c7658aed01220e3461581d709b6))) (q (ReplayFast.packedGroup 6 0x39e612a86671bef0fbc31d44c78492131c317410f890e043a6e7cd6d0c8536ce0f783888ebf1bb43af4da98b5219026c5c0e5039d14fe28c853e9ad301246d4453f8a7e190a6aec4831b15353e24482ce898f131c0d74d258eca1c0a1a5c3b70695342e1f3856d0c5d33c6274882a997316d432041e3812e078a648c265184f16ac3204bfd9b122d3623d84c08e2f120408746cf8d161da21bcc7170eed0a4622f80f081df00a4077428f811a16840fc426188aa03c210fc49f123d084e02482d083cf114c0f3416d88da00dc1908103033209840b686cf043d081e203864c80bb0d246fb404f969a05cc65c805d009e046461380291921013e678828f169a2ff401983791a16007402a81fd0e721a4435e81731972013c08181d9040e357421f84a70bca084c1498210842733c41478b4d17fa00cc1bc8d0b003a01543498db500ba069c0e08e78840f05cc65c8b4d17fa00cc14783791a16007402a86910d7a013c08181d919e21a4c6da805d1bda3a6409a8c91042611340d380e0809f33c41478b4d17fa00cc1bc8d0b003a01543498db500ba05cc65c842508da35746f68c9101c2069c0278e99026a084a027c425169a0de4685801d051e2ff401980550d2636d4678805d02e632e42368d5d1bda324406f814f08ca1a4435e804f03b203fc0b28549026a06541488207097d313670289d8974f10d42cd428f86f2342c1478b4c86f30de45d34c2780ba05cc65c8b4d023204746488cf11ad235721bccd4f184e357402e802b189a05cc65c8b4d023a2ff402b801700660d5c15b83071a4a1a4c1bc80549a4b2d3400b805f8d3a017a626c17319722d346138d5d023a2ff416c8eb90d2238146a782ef1d190dae219836a984f017436d8d4e80bb33c4613805d1a9d06f66d980e080bb2d3405a805c82671184769405d80ba35745a681731972047475d846d1cfe34940278485189a01241be82d680bb2d347538d2502e632e40998c91023200645fe8033026a06f402a805d009e15243488e0502e632e46e78e8d93b234926e7cd4f0c220bcc2624133809e115409985491b9d37b60148d689b9f3a647064d67808e373a6b1c02908be072c07a4d3f85de37b254fc461005a0af21c6c4411c6d05ce0278487169a2a7c54e817502e6045c088810f001a00241c685491aba047c6788c9103d2079474f823f02aa134c0a6438d809e05d42438eb3009e05d42438117022200240878b4d153e2a741c68d5d023e33c464881e903ca3a321c6c117071a013a0b9c04f02ea121c0b98d5d02561524148838d9c1a3a646784291809e15247594173809e121c5fe8b4d02e60a4416c82e5071a3492148cb4d1d722e9a0b9c04f02ea121c5a68bfd00661a44702817319220494088804b1a4a0b9463f417399e21a4c6da8b4d0036374c0a7844103fa1ce40278175090e2a7c54e81290222043c02581e903ca3494172846b094a14d4296819509a60a4411f404f9ac6013c0b98d5d1d92359c6488ed70882119c69f84a49daf3b245d3804f169a1ce40fe8eb917f93b1e0fe8ed09d73005c73bc03300a9359e6b181731aba359c69fc53b1a7d359e6a78eb903fa1ce47648ba71ac605cc6ae8467009e2d3463e84a51a1610e421e802d1ace3b1c1aa8d251cee0aea75ccb4d1d723b245a68ba7002e013c02a4ed5825e070c07a4ed3805a0aea768c01700a93b2e00b84670a7638de71b80549d9305cc6ae8ebb969a0de61768d3e86e70de41b983da9d6b05a41904ea986ae378a044c4670a7602221afc02b06bd35a609984550e93070407a4173809e358c75d8ba702e604ac65c847317fa015c0b486c0854711cc00b8eb482e7353c0b982a3192234fc16c8b4d174e005c75d804f1ac601543498d970e923b446854749889a3612151cebb009e358c75487491a7e3b246858ea9054611545a68ba7002e3aec027830d00aa1a4c0c68d97097e0a842248d690bfe359a764cea9054611545d3804f1ac62d347648ecb1da30bc46928ecd88e23b1a765c18d09813b267548ebb009e358c3a4c47f0902349465c874917f93b1e00b8e169d870c0426a4ebf88fe130237bc19b03f10a8e22a80f30052309c0168d0b01e22d345d380171d76013c678805d0386359c224834905461a6637b869900a93aee5a68eb980662ff275bc473006e3ad60b480550d2f3884080451188e2385a0b9c5ef1ad1013e6b1804f02e6357434b8511174d3aa602e8cf08a2305cc6ae80150012045c5a68511197204646488cf1005a00a46858c271d4e349469f830d13b21bec6a78d970526184414f82170692070c6b34ea7969a02d46268e471a9d14462408b4d153e2a747548c4d016a33c46138d4f0a220a4c3088ea69d531d5467841738012045c5a6811d023e32e46788c91005a00a46858c27174e0bac0b98d2500723aa462681ed021a05945fe805702ed3aa605a8b4c82e72d34678811d1972045c76280b51899013e08b8d63169a2a7c54e8ba7009e05cc64886971aba04741728cb919e23aa4692469799e2045c02ecb4d1a9e184434b805d1a4905ce5a682d9023e04646ae8cb9037a349402581728d2f2d346ea8d0b051f0ba469f41bd969a01761718d3e809f2d3400b8117153e2a74027805d1aba0a3c6488119197233c4240875517fa313402b80b5184e353c1498611042e06f4288804b1a4a) (q (ReplayFast.packedGroup 6 0x283201ac117005e00240b9850d01861be422780348187089c1e3829300e2065431d81071c5100be08b80c1044e0f1c06182f3005e05746df8f091c06242428680710c7500d62a78611025a1a0a017c2f3022e089c1e380350a9e184426284bf05ea10cc2188f0d1c06141c01780710e5a18ea01ac1170df21d8401a810d1e1a01c437c81ed022e291c05f829301aa24240ca814f086a085c0d3870105b20be4015896513ca25644c6893d180602d437d896b135a268c6da8e10886b0e8c3804035822e1be41798227078e06040be8183006a10c4084850900e237bc10a403580e21be408b8d67030605943b080c1018610d4545801300561c0416c875913ca256449e898d006a05dc02b80b512d51d664a6895512ba14ec408470192ca279449e8a93023e0b94037853b11f110d6786818302fa0bcc11383c71c06142c28684350c761cb401742f3822e10ac2168459089e116c70186f90222060c038817d05e51be63ac870112a91a1e34386f8931b265c08f898c9303121c0ba8ea292b3270c08f89ba927b294408f89d2927327c408c89ce909f287c08f89ce8eb31d644ff811913b91d6608e811f13951d5650f811d13e11c0649e811b12711b062a784811e2d1a262fd8eae8d07153c227850a8cfb153c2278ebe85e7089c1e3850d0a16115c31d42b9890614b20b9c15d1dc501060208a6881ff117c76a40fd8d3e1a5204ccd7501bd0106020898080e302fc788406d9c3e037a020c041133501ae08c8054808325645118041002e015c094806d013227840388041002e00cc02b8a971d962a1c035875509020f3c1ea804b1d4a0b4c16b82f30711026602b804100da365c094801707b20f1c18e83cf07aa01c454b806b06b21b04025848d147a3a9416982d718ce0e241798a8680d700cc52a82e302ee300c0b286fd1c9201ac04c89c50153011c0f6810c8133023c3414071825200cc1e783d5017e026424381750eb2291c37a89c5071e29540b98e4f06de1c04427808f0d1101b609480330df601b454b8099090e05d43ac8a470dea271452a8e4f02e501b637d86a5006601b40b28a4714aa0b8c6014041802e00cc02b8a03015227140208aa90232288c4f08ded08aa26c433e8071000d0106501803300ae1a8c54b80991d723884020409987b20f1c18e82d905c60bb41748a55150e28f453d84530572375c0048c7b0a920e54137404180ae00cc50186a3152e02a44e280171d721a4c34881fd1b2e381404c873913b2295407e8103008211dc543804f01fe288a07ec165002e0f641e3831d03b203f40ef8a23009e03fc5438c67147a1b044f08aad088214d42538aa10bca38c2360c3c707aa04bc6dc802d08c22a7c17780f59daa03d40e0836481ff12142a481350bf6079c25f8a3d08723612054ca03002e00cc07f86c11d721a4c3488d971c0a276452a8a9d0d7a040c0ec80a8953b10942368477150e2a743ab82f11b0a28f2360c2e305da29545438e4714f502a63488e05018202fc4ec8a55009202a2351c16908e61b0207fca03047208bc08b8aa90232288c4f084550cfa03fc0bc87be8cfb045c0b48a9701ff1524706860d1541026635186bd01fe01a404c867c956302fc17482a10de61b7c7338330955b0464176846d0719032620180c89553280c08e8a86895712ac1504a7388760474252499f8942363463349899ae60a1a484c551031a060c4c48909133d291e0258e929213154453985450aa21efc2a783d9078e25945498aa9006605a450686f515623b2c4f6845b1e1203c40798aad001200b42f3810d0632291c10289089d970bb4220811f1d952a2e1e783d5009612341ac82d705a60bbc752838893cb279408f8a8a948f29cc1868a469bdf182431d4c91880632446b78dee9d9b0b8c7664f1b92920b844a64f19890a3a8a78bc44f09813a862668ea0937f194c31d49a7934e02d44df4f158d3a0182760c44f046a0f542668e61086e181c2fd85669b4b36942844dff9bfe0182093c227046a120409384bf04c23c340898587005208140e840f7805203da51ac47b0a5125164a282eb05da28d24a2c94d05ce25122a1c54309063b02789c64d0a51020e0158082858b00e41624f1188420a5c06a4a6186220bac1504a4d949a0b8c53046998d320a82787c945005a24e2786c0c10186004a785c25d050d1c661f982530e313c260e180f09e0f0f8c74c46d984b2078414386d90dcd3c1631584d107b53c0e15482fc83970274051801281ef072c07b4f0189ea13b421b4eff8afe164421b4efd87f6309c6ee84108b3710cc215859a9df70bf417b847f05ad309e1328c269df30f441e583888d571aac2084c8b99fe2cd416f8d1098af0cd41a64af395e6322c08e8c5681ef117c07b4ef784f63bd62e08ef388121932778c4070cba09ec3274eef850a0a2c3204eed87c61c0a775c24f1b311da61e083888e1f1c3c3b44ee98a323b9e13584030c853b9624d85ec9dc7116c0794ba788ae2e9c2854ee187d218c276fc45b01e1309e1fd8c268e370fa438d4edd843606ba76dc6671db3161c31d470f8e1e0d3271cc1071c7136a61ff8da89daf097c3204ed3849215cc317437986f20dc2764c5190c853aee0cd81d09cf3161473c4ea787960c7274fc459057532462018c908d9f0f9c2f486cf0c5d3a661428e8d9af218c273fc3d10639) (ReplayFast.packedGroup 6 0x1422748c62b1d213a9619c839307e20a941b04e93889e12fc21885089d13028404d8012944718a451149bf84a6161c4df4dbd87e236f270fc3f50c7a13bc70f4e818ad619fa0f1c5ad03c50d061a083da8513090c144416b81f205aa357c6af0d5202da73dc56900f6315a2e4c2750b910a3e201826b1ae235b41474e75839a117c0e84e6d809202ba730c1cf08b629ca729c3f509f218fa727c7770d62252271ec45b0da538c612f82889c53102c06641f98b8607e2052c40b014a033238ac4890bb50d8e1e983c506c5100620087149c4315643434e1f92821cec2418de49be3121c2954def890212fa05cc0b90d5d377e19f85bb0af629ea6eec08b140536be39d8a030bee19ea65fc26b080632fc7734b0985ba2c9257bcaf7161103ee07d8c9a9b4f0d141ed41b7836e08fa6c9c35d18ad07de0cd85c303ed363e2e189409b170ffc4d64d8584f205022e4c5c9014a07e26b7c3e9061e18c257bcaf702362d2a075c19b01d61a9c3148d6e8d731ae42ba4a8b881a09f45454d75848a18ba6b9c6e3043135be0cd86a704e618ac4e94d6792fa074a4e5c2511396073269fc58b01ce074a3acc73b0a3e1d62670c22d02c5337e27c863c997f35bc063428f8c820a3c06345238a461cea65cc311197d320e1df8ea698f718ac0a2823e81d70944075858b039d2ac61728cce8d9f15b43674aad8aa2058a554c04702212a862ca81d0953b364c275498984ba26244a44a97854a0c6a549c42b1d652a2e6d7804701992a1e04b80b694ff08cc11281ce94f7067c2b346878d0e0172539c1cf03a229a601480f294cb09641444a55833e15ec6f041d78b82075a51ec19d00250c5e1f882a5062e0d8205cc6a9017127c62e989f0945f0c04181814c944f1d9449a4a23833e08fa50bc9cb03a9284611f8145086d283612881b11d11004600880ae9407103413e865093f7149c21b49f18b9a10da4f6c1451d85279612c8d8293c31494761431787a20c5a4eec4e31dc105ae289816a93b70a9c23149d3886e171c08481f6939708cc0b145c78b7a171c21b453f84d214fa382c2db0e0927163118dde808b0b8402246a3807a1a8a061c5510185270e2368a7293830914783434d87be0d320bbc03f02ed0226170808893770b8473a49b185ce320a151c03d054526b61348ec88de3119c3784435887a10d2197c44b065d26ae1288d8a92cb00dc75a4027804e3a02320c4030c8124e613289648d83094c49c41f388be07ca095c12b0d81268e22f8f0893370f9c76941e788fe079a02ec02500b9265e0158d3e8e5f1204397498d8086393a4c0cce10bce337a4bec02d1cf525ee0168e3c92d709ac6b88d6d0806190406385a1011a0e22320c26b0c8125961ff8cb892bb101c13b864c92b30fb4211495187f610424a6c97d12f60f6a38ac715018d25262008095018d25162088ddd0c812506206827d0c9924f61bc86409273161c31c4935848a342a498c02b06a63a7a427c5050c791dc62df8e6c8eb309f4206873b0c9a148473647558bc229d2396c27d1b4d0c56189831507b50c8601b83208de310ec37847018a8a3c6235ac4cd0d071214294443588d2179c253432f835a0382179c39b0c350116022808880e32544038896483e704bc784407180e22502080c1f30201024604881008473161431d4227826a1a22096c44d0259049e0228126825b009c1508d8f01bd049e23c877081e31ad46e940b39b76374a020c6bd1c0a37c45de402f808200bc05940c38c6600d614a8672805f00bc09382f3006a27ec08c89da806b08bc09680350a260bcc2a7844f022e08e40b9815d0052041c078822701860cbc25f820902f20652197c54f089e0cba113c44f02ba041c2a78227065f10c4701850a844f113c0ae80f1020e153c25f85871c06143201ac2f30a9e045c1e7822f065e133423d8e61044e00d43068f12844f11ec266854f089e089c11a817302ba00a407885091d823bfc0e8432f805e29fa179c44f022e153c24084bf005e0f3c1e380bf14361834149842301a904b6227854f022e00bc3448a1a824f00bc4a84107805a05ca061c117044e08d401a81d102ba0982059c041005e02cc4a88a77023a27ea059c041020e045c061802f02e600a40598951138202d44d54107805e041c4a8410d8a8a2602083c02f020e29da059c0c1079e0f5405f8047011607b476283850165041e017811f13b5030e50d802f822e0f6411383c7046a00bc061845b02e60574014802d01e20c640e88127020e0432093c54f0d061814096410d8eaa2502083c3d9078e030c08b8173005a0c6400a800901ae00bc3b08107021a289c50b8a1f0a7625cc5088811061a10fc0c98ab0821b00544a68f0f1262257418689550a762514729410782ba116c2a781270a19030e0178941022e00bc01a884f089e153c24084bf0c1628ba01ac939128100be08b8909022e00bc0048173006a113c30884bf090201c40618964806b00d40c48117005e00240b980bf0df2012c4c0807101aa259420789e5131a24f421a82e318061bf436f832f0a762a4a01ac117005e00240b98035060e041c37c804b130204344f2898d127a0bcc21ac06f023e2992179c2e318061bf436f832d0a7601c4549410d929a24d44aa895d12923c6c601853b1c11041e01a811707b20f1c30884c505ea0c62061c9ed0232)))) (q (q (ReplayFast.packedGroup 6 0x1064f98041142a04c4510843f12860b7c23c801d006e045c71b80e78a6a3a9c512853d1431010631586290082288422a8f1c808327cc0208943006e03dc5168477022e0bac0738485145207d463e84b78a6a14dc7538a2483eb0bac00e80371d79039e23b8943003a045c3158629086e116c0738a250e4a1ccc6cb8e5d143103de08b862b07ae18a411e83cd078a189c3ab83830912158416c85e30bb210e425b81d90bca1c345104041822e18a41188627046e07d4098894313e628844de846d0d0628b453080f7142616240208a150912178c1bd8a1c8b1310fc314862718fa129c29a85e51d4e1dbc7c68a24808311b401b804081ef250c0988a2114c211b401b81170c560f5c11e83cd078a11842b08a1501ee0106020873081ef3df42418a29079a0f1431583d7047a11842b08a15128604c45108a6108da045c31486250b1228ac07b80e502ba165c51285e51cc9162621e8045143103de4bd82290c4a08dc07b8a1d0be20d542c44a6185d60b945098a1509123df2341c94313e626f40988a21022e08a411b8e550d7a1cc43418a6105b20bac1728a1d142628547c0897b1eba04ca530c435145603dc05a89a48e4b18a4312843f05d6129c21a85e50b2e28aa341c131144227cc08b89bd1caa1af439886bf1b2e11b44a1818702ba28944ba8a6114261c9416c82e50266287450a83550d0628ac51485e709451c9621d89f3137a395435e87310b4211b439284a50d063e3629b8a2894c3005c21d8a609d4f18ac3128ea68d0718ac31386829d4f05747534f8b86f6178a251c43b0a6e128a7c4ca5f14920b7c4b34f878c4a189c21086708e4b27cc4de8a150e4a28b27c2c953149e0b7c51c4f8380ae1a8a7c0c461132d3dfe1be82129efb18ac3148461086d12ae185844509560cc216ec43f05ba38fa7bdc46d094d0b1e021836f058d000616d830b088a0b0c00082a09ef314e4265815109d53db61f88dc19b820da2080c46d02013b6e12f83e31ed9271628c89c4989f09cc6274c7b84a60fbc76d40e38046112c071414184a2050463d852c9eef2d0c68d82e31a6501ae00d806a8e9f11e43a74f7582322c5a7b9c3d107860d827b8c3c908453c3e1f88360801f003c78745fb8bea17e42fd8ce29edf024c13186aa8193032410c4f6d848a37ac4a84e8d848a139474682889ed7161c7a74f2189f23d9213ac65304ea25042778f209ed313e432a86368cdb093c3368cde847319a411c4f6784f6192a7b2c66504e93b0e2778ec29ec713fc2c7863e9ec3090414349e187f21042387c99b0ae61c3a0fbc20503ed030e30180c28a030954280434382922782197c023065d068e0d1834282db04740b64f2781823c9a6e7c3fb1b9e104216ac37d05a92c7658e82e716790d7e0e7835f03993d7e22e82bc9ebb0d540e84f5b84ba25227acc27f047d0b5602482d49eaf123421b4ca7823e04646534f558296135250bca17056d3d4e21582d49ea30f441e183649e9f094c31f4dcf9b9e1c7276bc3fb1dad3d361d78de99bd20862042c19f16dd01d603a80849e970e8417d4f4985f20a9c21b4f478016067403f8eae9bf70cf46fd4581833e160267ec2eb19f93d1622d850e9e8704cc18d4f419b720ad46f1845d03a5396e22b8e5b0a1d11462288455039d3cfe12f8df483c309940f04a17805a285a79ec2531dfe18fa4a2c3fb1289369e0ce8237033e369a6fdc19d1bf538b637a8e2d042916062c08b6e9e7700dc7654a1184a2284279cc3e307be208265cccb919a1343e6878d2905ca2cca716c2770ca1326622c82b498c708ac11081d491470c4445147b9848609143dc46ab87fa1aac0634c4f93e2194257cc627033638b2574cc6315d2046c08f8af895d32ba408e8c4e98c7318c64c811916212bbe79c8aef0236047c57f4aef95de047462a4f39990a2cf408c8cac942f09440158a169ae735c46b94e759af208626c1c4330856165249ac935048a360a550c7650e3516260e8855b1cea2a82008c4e91381003600680108af315e42c44f37851a36a213ac3f304e93cd613389489dbf25f476f831a9e67025435789489a7f113c369459788be165a5ecc20b1a7d160e5db8bd9023e2b32280c5010b0618e2764c11b16690a461488edf12f603bc7644239849e08e20d7c241035d3cc62dd833f07091586244856098af01f462b46858276091c3424e4f84d6393c6d44d9392920f9403e8d930d5927763b289dc83571b2c34281ab02a53cbe1da8630909f09544274f2d84aa08fa795c45b0a0d3c8e2e08f229e53170c328455f8abe165a759c25f1d650d0e1a185668db3066436c4f278c52068c11f4f25848238c240dc07d103508e61f982389e470e5472c40c981921b8a790c7711e3f0fd427f85830c6d35ee1fa863d0c7613bc27f8d7a9e3b11fc21b42758b0a18da052c27501490cee32d8d8e834b0cf419d81a49b4b115c6d240c99ae2032278dc5bf098139f60168e7c8b13162421b4f1987960c62789c24302a527ee29289fa9e2302843964f0f80120212786c2531cc218fa784cdf91d5d3c1e0e88029039d3b86201826b018d3b56129859307e618fa064c26b01913b4e15880811b453b261f8831f07a20da2760c3c901993afe16482fa828f051c02d4139827205e271cc0a11c713ad622b85089d670a343214eaf839a39d40794ea788b6) (q (ReplayFast.packedGroup 6 0x189c25689790a6e0c442648a6d1112222c3778d9709b210dc399867f09060b742d18a708a2304bc0738025092614d4256812f0b120afc2498041135e299a256c44508d612943998d971cba110e2648978825f039c2c484930c5618a4312812f14d6116c2838535134a299c2358c81068e0d245318a6f0b2a180453a412f8b12110c097845f13261794288862b0c52189453e8a790a0e12b421b451187ae0f341e283d313762532097c0e700f6110c1b18589057e124c020812f130e0d2417b88748887039c2c484930082110c43d8725025e261c1a488751362144454449b18c5618a4312845b12fe10dc2578506825f010409747258b12110c43d80e7008211ac635830d1362220429d8349154a1c9454d4c6b81ce110c43d848f057e124c020898706920be443a487b8c52189422f85950bca18043028a951376262a221c0e700f6162424983c507a60da422f887b0082124c635844311220e844394c6b872621ca221c0410886223431385a91129313644585a91105110e22f862b0c4a110c4b6c15d0a1d110e3138a890886013a43dc3470c561894313846b190214d42838aa30c0211e614c867281cf1624020847901ce04be186887e81cf11e4020896d1ac60f4c1e280e706c2162415f849310f604bc4d7c30b05f221c24bac46b0a7a31f2097c041135e01046b1898710f60d1c2498933025e25fa43dc51108aa124c020862b0c521894313830b10e2222c1d08393073a10dc443888308fa12bc2d48671156511e6020896d1ac60f4c1e280e706c21624249847914ce11546268a6b10f60c444bc487b8c5618a4312862710e20e841ce843714ea1d56257867088f301044b68d6307a60f140738361068e1624249847914d625e4188887107420e743aa8a75052a286223cc0411ac629bc249845b0052253c097c479025d039e020896d1ac6162415f84930c4a25d4537894f007200744bc8c6b14ce0be443a887b0ada039a635c0411ac629bc249862b0c52189422a8c4d14d60c445158878989b1154530c62b0c4a26942834a2b9112220421b856d0962221a43cc62510ea21ec2b68a6310f2182c53a44c9804213224d2c54d14e925d64b68975134926d62a6898a8a231154249862b0c4a24cc4c1801d0a0e1504288898492eb0c3418589b512e926de15f82f8936b01044d7c02908b6260a4d2c96d0b120afc249804110e222044d28ded05f126962c480410c4a22242498871057e18ac31489a50ada221c17c845509f926964b680411ac628aa4b6c589057e124c02089a912da21c44d789a511020bdc02086251112165c4da856d110e183c4dc49af935225b42c4849300820f141e9836906c6117c4db8a61135d25b6186896c936f18143138871110e222c1c98883088616a44db4a618c561894235896d136214d429e85071365264e22f8992949f070c1b1859c8bc3183c2f045db8c52189c24581ef0bb5290e315862702ea37c23a4c11d141d00a6014874894730a6433b4a13952a179c5574993808218a43128d6306c616524b2c8ff0a3223e23a6c67112cd13f6258843689270b6427e8db909261d3417182df146d1d364a782db128d124e16c84fd1b72124c4a58a3305d2292a27ec2d909fa04cc2c4c3d7078a0c6227ec4930e9a3e142c4804105b213f4262860b1f111d363a6858909261b6c3b7c76f149d1d362c482d900821d3427e84c48edf254c1718a6289fb01041eb83c509fa25f418c474d8b12124c02083c507a61d3473e8cd91f091d3611483c5046e0f4c2c683650c22074227ec3d7078a13f418e45898b12124c39ec95714a60b8c533458989261256709894f05ca292a249c49314c207d416c8495147615d66dc849780820f5c1e281070639125653082d905da12542ba8497023a16246d689f48b1311844bd89f88aeb17942518f7d0aea179c2c4876f14dd15d61e683c50c560f5c11e84610ac229c2251c5e50c52189c51c84a313262912251c5e50bce284c3b78a42892f28dc7be848514da3df423280410aea128c24b45759b720c1c020897d029e1ccc39e857509d7132c29b84ea8aeb010424bc10714d5125653082d9146e010473e813312ca070c1aa8a1c892729840fa82d90082255c4a3897d1cfa36e40998575092e10ec21e8493092a256c4b084fd0b1a226a2baca61128e11847be848512be0f341e2862b07ae08f42b0896303ea255c16c8133068e3df423280411cfa069c4a9835512c2179c2ac85750e9a19fc265810712b5298653082e705d6253a530c1f514c2255a0fac45503e929861748a66891318a431384891f1528b600e8e5c92f718ac3148f568083049402044799b1a25ea097c43d08d638fc63e85e50a6a11e2020c12f008126f631486270bfa264a38ac6290c4e1c523b7c6290c4a1dba4c9c48906f617624bdc43f05d63a6a4b2c43d14dd165e3148625038618242cb476f8386165a2f0c2970bc11d5e18e8db88e4b151475346838c52189c2ec85db06da076425bcc6b0e9d07d631586291e39039e75e82dc8083250c4f9804114263df40738a1508fe12145108a29096e3df42428a2908fe28840fa87310d7a25944c945898c4a17942f38a1d14560d546c141f59efa11fc51081f505da2862073c0e70262288223cca1d1f0e28c2073c94313e60b9407381f5189a1cc20fac9c301ef289475385511461) (ReplayFast.packedGroup 6 0xb7452b405d800228cc02e8a53087e008407782f90b12124c020862b0c4a189c1858a2d11e221c43778d97023a1ccc50a89f7004a0cdc52d8a590996119c74086f080bb03bc0008a33003a008424984550316295c222830b05421bcc39f805d029e09840f78a5884c314e474a405d800228cc010818b14ae0c2c077801d0926111415086ef08aa0104315862904c210dc02e8a5b03862852077c00101de07d44a541ef8c5618a4256418b800207d42c4818b0a9a297a077c0011296162407782dd12b503be077802109260104315862912ae257c4a38485086e117c4b081ef126614f421d8c671b2e1ccc250846d127e012c3b041ef8bce258c4a989bd128503be010849312ae251c4998c670de61b7c29c832c80bb119423d847d14b2297426585590cfd009602086290c4a117c6b180ee8043162401082dd14d5008650c8001149607d4533829f14de008451b8493008200944fc8d95009607bc538805d0ec229b202ec4690ab210fc26586f11d621cca012c001149607d4533829f14de00840128a37087e124c02e842b069229b41ff86f0869307d4533843f09260d241ffc7331b2e110a1a4c46d0c56189c250853502fa14aa02ec1f514ce11b421f8493008218ac1eb8629047a0f341e28561005210dc53889a9090a156402e8e8f14d90a7e02086290c4a117c6b18a1901df165c52740258002292c0fa8a670b12124c4bc80ef14d6009414f8a6e804b009450c40ef8c5618947a24025804228dc3128311004a244c531860f14e9009651b843f0992365c39986f114da0c4453a80250c1e298a012c8af09ca152c48840218bce29c450c89bd14c5000600089790b12009425780010042299c26c82dd07fe29ac235849300820d2407781c114310d2621f84c91b2e1ccc6db831114de0f1431283d313520da41a488ad121e137c36e84e50ad612821ffc14f095e00040108a67087e124c53583ff14da132c29b897906222a7426443ff8002008453380250c56189c1ff44d9887e124c315862705ba29ac4bc831109921bcc39f829f029e13ac53683ff866e27e408e894e853f01044d18a18804300042c4845514c2115400084af0b12124c315862914d600845368471099610dc23e848114e227e44bc84450c4e0c4426486ef1c0a19fc3a785590b4a16bc5318a6f0c0a2452010c0010042151c53a40218c5611ec3138528800318ac3138001004211ec2a48528804312bc010830b061a162416e898280430004257858900420a7c0c58a8914862804222849313b21bec4bf8d9709910a7e0108589057e124c1ff829e8893183c33943ff8002008452185890316009429e8a05023a256a010c0010a96008429a8493152a25a470480e6804314d4000854b095e00844d0433782ea121c29942c188d610fc4cf403f8b120b72010c03f0e0900062c4800100420b7454c40218042000425780250b12124c222830b12be007415086ef1b2e381439982c10aa62aaa160c95f057e189c54682f908d6047470788f3058a28a450385e50b52176c5534021800212bc2c4818b15320c2c22284930c4a261401084c90de61a7c4ce8057120e242c2728060853f0be447740018b1212bc15f829f0002124c27e818b151214ec17c88f8831718ac3128f2a8003162416e8589095e0a7c0004043831619d2000c535095e1624249862708920c2c4868e0909961114238800105860b04377804307fe1d0c33f851d0b5e0cdc134893c889312bc2c482bf0926260c18682f911d90a7e315862908aa10dc22a84930c5618a4312848109b2141c27e8a0513b21bec6cb898300420c3414f88ed054212c41a384490b2a2a6a27ec30b0a72241a26cc455092618ac3148535025e0c2c18689b5130512be2c4862b0c4a136451d8455095e28fc283854d149112be26c8a3b146e18ac31384af0a6a14e451a8a40825f241c09788ec895f136451d8455146e124c4ca84fd0dfa1b7c25744fd8c5618a44ec8c0313ea388c52044d9946e1624249899501ce1bf436f82dd147e14f4257c977065b0c3c19642dd8c56189416e40e7807e31fa012c0250b1218ac31280e7147e0b7622d896c81cf009451b858909260104073836310e1039e4db802509260104315862908aa21cc0738a4508fa10da073c455004a28dc020862b0c52039c16e8539148212b623d843681cf01040128455146e162415f80e706c70c3c4bb42dd825e13f444d412f895e10da073c5e50b4218ac31483cd0c4a189c1e98c4d086e0e141cb8755149100962c48493008218ac31486250c4e039c012812f088a0b7422a8363061621c4444888b054210dc3778465096211ec23e84af110e221429c84d9154e168c33f436385ba115409780e700f616242498041095a14441b187258b2e2862288c6290c4a16543038a18895b01ec3158629078a18941e9836914de21e41a48a2b1132138c21b84af112d0b7609780e7004a01ec2c4849300820f1431283d305ba117c1b484ad08d614445378349113222042718c808a2339746c68974895b299c547830b0692220216ec12f088a039c01285890926010431586290c4a189c28882dd14ce0c2c444888b0542221426c84370dde14e423286bd151a19fc711848314022a442d88bbc85bb1444097858900820b74185853d11090b76235812f088a039c01285890926010431586290c4a))) (q (ReplayFast.packedGroup 6 0x16a44684457829e123c50985e505ca00044f7801b08d6110431285ad0b4e0b1437d86ff1b6a3ac439c80e109be02240d38aa30a6a3692197c6250c4e24142d588ce804f00044f7862b0c52189422b8eb50b2a053c1a38355004e29220f6c00113de110418f8a5f1462189c0f68129065d16be172800113de00e400d8ebc865f0b94235887d10ce16d42d58e6305890a8600082a113dd0c7e2cb8a85063e0cbc54a8e470db627244dc80b512cd0cbe1978a7505da259a197c00113de110418f8a850b5e2acc51883d7078a17844e485ed065e26e44cb835708b20c746f145ed8d6636d435e87331caa10d45078aaf08ba25ea197c00113de008c314862501c20cbc0d38aaf0c1238ea2f0ca85063e16bc5598a31000227bc16a837d085639a44cb8aaf137210d46dd832e863f17844c58a75149200044f7862b07ae0f14312830d063e0c640968871029e06442b5850e8bc329244b382e914e916be51889bd1509165e00089ef0c5618a44b3811f02322a545078481025610dc2298a4914ea0ba418fca49154600044f7823b07ae08a41e2898b02c60c7c0a888a28b1308cc11281cc8aeb17ec262456b8a1a116418c45498c4a189c30586728893189431384488a8f2c2c58882e1161914de07b87968a67002c2f9448987c6122228ec4070c91144613b864e89d709b4275450b84023712283c3fb135913f613489c489f719644eb44eb84021bda26ccaf70232047c65b44c984e2192a0e8c2e103a1131e67a8ced0bce33da257c659109d12b61298ed889470f8c7b744a193ba1b9224bc2e51635124e30585f91281123604a86aa891310441228dea88f33b74143446f9bd2104222fc27d1de91116692871e8887095427d8638817702ec35486e7050d10fe7ad80950d5d109e263876d04361ca220bc49b19cd0ffe3af85ec866f097c19b43d3848a26221b1c0f303a50d261fa89be83f3066c13b81f8866f090479b432d848a299216ec3fb1e7d0b1e1348dce8543047c4b341f784ee07da14fc3ef080e195c211426187de08f62028422846f11d416341f588120f6a0f7c2eb161107461768b1883171084680417785da10fc00e82a11c3a03d2097c1e9084d03fe21584310a1503de03e87a081eb00cc176805481df00e4036c01b00d9022622084a480bb015c0bb4041849613941f18630807f111426440219b320fbc06a40018042286401f8041000239f423083c507a6070c014836501dd010e2e28384807f0084021803f14dd010e0108724807f00fc00080411cfa08a411b856903a20d5c077403f804a29d4010c041000200fc0108043020e295a021c05d000215d424b82ef00862a7a02ec02101ed00fe01080010082041c4ad8a250042000402081071306005c24b8a9f0aea3df4232849300860bd4544803f1532121c502811d1c2d00fe0208001020e00842ba8497153e010c17a8a890742118401489b3005a03fc01f811d016a28144e382931d9d00fe01c8ecd011210f44c3402588421782010c02100023df423084930c5618a424b802508f624cc4af830f0a7204ba012c001092e2a7c2ba8021004a017407a803f05f503d61ce82fa807f189431383a10e9900960008497153e15d401082ef0086250a010c001008225f40c6802100023df42ba8497153e010c012853901ea0bec242803e81eb11ec51440258042000424b8a9f008615d407a8f7d079a0f143128627144212c40128479084503d60108041000239f4230862b07ae08f41e683c50c4a189c247818b05f603d42b08423092e0a6454f86730086371a0c5c575000103d61e6800108c20f1431583d7047a123c01082fb0ac2135c0208e7d0c4a189c18e8a9f0086371c3388a3080870004230802d00820f141e980f4804300047be80410c4a189c01082f505de010c243805d092e2a7c7a5839d0ce207bc0c58749152907be29e8a9483172214187898a81df125c54f405d80020104025c18d12f9010e000802105de0bd426b804112fa18943138497153e3d2c1ce803f004a010c2aa403f8a7a14e454640258c4e1894338898b061e241a010c4d700020f5c1e287568003124c020802101de00040fa803f004a291c246804b12f610e422f87611b5a0b5c17e837b0736017429e818b0946060c48f418b8a7a0c2c7268a2c80bb28ec5478a8d1522007418582a1099611bc2ac8416804b00fc00081f5004216240128a3b0616017431586290c4e121421b8d890a962a5202ec999140208ec1188a8d02f205a445f4025807e03bc01084930a7a00944fa846d023a00dc4e187310d7a040c1b181d9000207d42c484930082189c438888b05fa12242518a45110e16d41cd8882804b008401f853d000203bc2498a2d1b2e1ccc4e189f3004a28240c58e0f0bce01720c5c46900bb282c4de89fc807f008402e803f147e0c344c1405d8b12017416e8a3e80bb00040fa858900ba0b74544405d81de007400081f50042017417e85890082189c21f8e010dde365c35e87330316222c01f843f03160004077849303de281423680371ef6040c0ec85ab0912013a0f7c43f03160004249897b08be2a6c21a804f137a28920c5c00101de00842c484930082047416e8a25140a00944de804b0ec22a6c0278a9908d2179c29d84a080bb00040fa80ef0b12124c020887105ba2a2408e8dad140900062c4800100ba) (q (ReplayFast.packedGroup 6 0x190c29c8412887b0c8c14e8cfe8877197422f443587d608f2219c6ed1ec10f0e2048f22871b19e46cc422d89da08b432783bf0796366411284d4845b08841168d99078613521adc9f106b50d962e8829486c330b460580b516190cbe72788de82930524761432d92d61b8a0c3c1870c990ca61fc813c864317442e584368583091474c408386ca020c1b0429588121922063c6af018d0a16129863a82c3101c1f7864d030e193a04cc01b023200dc04c810282b305640b0823e847711f42b184368453101c297420d8c760efc3b8864c83bb0b841948e1918fd076e00e82e9006e1a620dec431040a066c219842b13a5061e2418d99099a37920bdc5c312b905b62ae83510b39059e2908f00827f0914785413d87be1042093c2451a1635e41964091880a1caa044c98d06de3aaa022c5df15f2176201fc1910306063429a8d2d007e352c2a78d4701120114643897d1a0a2d045cf82e7023a32bc66e8a470dea07cc68c8d551aa6179c16040899682351c6968bf3173e0bb475c86930d2207f46cb8e050e72319c0738d051a3225f45238c87195e11b4044403f9a5a06440c68bf301222d0401f8c8700362e7c1878057024d04de20485c10c9100fe4be8d05173e0ba401f8e1d1d71049e0a88dff15d902460c88183031a02446a385531aad02466968045190e25f46828b4105ce04745168caf0dde291c70280e71a31011608f8b40804f0b8463b80e6804b00940228091004e0a641e68231084212547bf80cd01a900960128027012204dc31286270532049c29a8228826f01146d68494824f108451c410187ce1c3a012c025008a04042478001026e1e6a080c00113a2046c4f94045808a009c2a9809105321522048c025143901ae227854d0a1101160128a20806b00dc0354025804e0004313832f004a110421d81270186278a012c101004e08ec0228091004a0cbc21e8435071a0764000813d006a1ccc3988db51c0a0a5c09f89eb003603840d382110c1e2a0a09fc0010c4e17dc22485dd06da1d3c4ea801b037900d623686250c4e00d209ec32f004e08ec0228091004a040421e8435071a11b43128627027a1ccc01ac4a5006a3dea09ec13f065e009c11d804501220094080843d086a0e342368db5027a3ac209fc027047601140488025065e040421e8435071a076c0ee846d0c3e189431385590b4e16c42538903120a21f43988603041a1af44978aa511c60c840b382451c160a1209ec027047601140488025065e040421e8435071a076c0ee861f0c4a189c0b6890510fa0a544718245050a1b8c3728765027a22a40bd8187117a240409f8515125a16ca09ec13d09be3cbc2d9416d88da000430f85ab094e1cc439c86bd03fa0c8428d813f14da279c496801b01c2374c07a824702d90e360ec843d0002189431389cd13f2281c220801b0a760e342338295011200e4399873513ee36d436f84491ba6282c0a784571d62132c50285510a1a19dc183840f0651115e31385590b4e16c45048603120510f6000811d023e273221ac101065e009401380450476024400086250c4e10d44f38a07052a110423680370e1a040c2f286bd0ce61cc429a8088886b04041978025004e0004312862708ce10f401b84350206115c35e806f13d61cc414a853b0bee270c339855113c510f619784670202009411d8027000218ac1eb83c50c4a27344fc801b0a7602243998db51ba6053c4b88aed087a28121c6c001139a006c233853b071910d623380010c4e00dc08186bd0e6210d422b806f13d214ec06189c313c5115e23381030d7a1cc431286270882022438680358a6a179401a4101865e0094013804504760244000894f127e257c49d853b0882046c0808936889317dc38a443d8aa215ac284410182d200f4080432f808a255c022802704760244546800113be280408c802500363adc4cc4025804e0114012832e858b1a1437240918c4a189c14a854b0ce611242f286030bee0242093c001088210f44f440918002189c048876f0a5e05941628457129624ec49f811b024d0246000862b0c4e12142958165065e0b1422b8963127624dc49f8469088200f408d809088af115c220801b023e165439884b70d7a0c844fc45959ef6129c2348a0a896f1cc439c86bd03fa0c8407a898e88af00044e689e913d604741908e1b08690b1600089df14022a444cc8477007a255c08c82c4865f29e44a982ed14c508ee013823b0a96290a11dc23b0a6a009c02282950892298c540853b14f108ee0138045052a0cbc114c027000208ec1eb8229078a189431388ff11fa23e44708551155a229c12f831d114a0a14476842995421b92197cdad092a1cf218fc46b01110b1634b806a808b011401342a1923a230428c891a83db259445d40458c1a04d46d540278b2e009c18f8a5f12ce0b8c53a4027804e2a54518813510e5009e54289671462009c2fe85db141e0a8418f8a5f000227bc22082e50d06120c555804514e9009e150831f14be00044f78ab312ce006c01c82e5004e272470a898c804f0c7c52f896705ca00044f7801b15660a842358441091e189431381ed141e16bc71f80890bca284c162853503b2009c5de84b715461afc34085a90b4a36d4214890509be374a162c31f14be0b9400089ef003611ac2208627065e16542d68457058a381c06f4595896e) (ReplayFast.packedGroup 6 0xeba334c25f04ba2132145c28b14c9004600887fe88d319a425643bd88d20c966c8804085930e0c1be861280230b24008818306490b267a682c886670ccc1de42c98592240e06787ec8513097c14442c98592399a39fc07d01b23012164c18100210a4e2738cf080231ffc00883250525010e16480428023064c008429380221cfc14940ef88820b9407748c9890e2aa208ac11507090a4e1498cd68e7f0a6400845ab84ca16aa0edc3f10e7d071e08c81da815f116c05741b7838e06da0efc26d03bd0c7e08f831e888f0c3c2234703848223220b3c65302cd09ce32d8702837b09cc0de416d88ba05b2106c6530419111e2238f789203096c12e8836907f096c12f825d107d23f612d825d10750a2e1458c2691e70f7c47e44f58caa08b427a45a79ede235a008c0111ccd13d612988f11dfe0f0431c84f51e020c8453d40118ffe169c47987ed064a20543df8011031a1eca47ec2411be9169e3f685a707c2205c6f489508b4f23cc2d38325864a204214ac65b052a04da478c2531dfe18ea2d3c8930caa1d1413e822d0b4e13d44758211128223c467142958e06147c14a401184b6004247ace8d102123ce7a687ec91e30dfc39648eb84a6164431c475b84861d6a473c8b711d6146447348ef9bbe162c21b4305860a3d52163c519058d11de22080ee813311dc04c47a18f4230d2476c52f05723bca0fac62703e9238e17d82f708a638321c3c33f11c5045608a838691c7173c2ce404387820efc02146ff8dfe325a469cced162e047464d48d1982e2ccc05a8c38919f0f044468d690709232612487f6852b15e414a48c184a235fa2f0c2b508ba178245ec339070a012472c4295872a170432d861309720a52457c919122e309c46948ad84be096c46448a987ea3cf2044c47501110f0e4fd85a8852b0e5419c84090b820f0c32d82951afa0e12453c3df0fdd2296158831a9147199442748998cb6117a449c65308bd0d0606083408ab336e42298ae882b315640ac40a7814e027c00945c9840a1722446c3c11d09222e0cd81fe9113140c27984368ebb1d7400942a397422fd46588b431912355c08c82a2910b175c2e784369107161c39b456b837215aa0dbc001036d125e64581ef092e33e243dc4b1096a10da080c07d020121e678285ec90eb0abc787475d9c56016a2d5c5ab0eba309a438c28f0e391e8605a8c128ee31dc47b347978b7227ea1a6c57100fa0d3236ec42f18a50506022823302810bfe17f86dc8edf05540ad823e8ed717fc0e9476987da1d861d1870e808b288c0224317862e18ba090c6c9024111161f1844508d11d7e0a3801281af094c26b863301ad0a3612f828d135907ee10b81fa8827104c6e147599a16364409e40d783aa035c789475785523bea324c5d509d517162c68ea489db376c3964167937e1b04129858707820efc27a84ed041a1dc4115856702ce19222ddc5c50b7610da3aac0ff1d451d3e13b85cd0ca11d3619f8a7a845b147c116473988161ce22a4cd810a91012e0258ae88e930c842d3829504f61d0e242852c8e7f0a947b98318884f09141f18427096d0d9629083648e7b102413e873983960332381c521026d132e1f184cb0e051cd620684fa85e31cd417782f116791cd659382f516511cc618084368e57164c39b47298cce213a392c2b7056a00247a94637856a326422e86368d1b04d417e44798dda1a3423c45c98336172218bc5690c62135c18b471589c60b02387c4070cba108a0efc24d1c4d02660ef80988ceb0e6433a470d89de10da080c99b02021dac1db86e1027913ee138824f07ea13ea382ce7d0b1a04ca37fcb0f02323182209c6eb0dc21b8c6b6825f07f60f8c20989c08def197428e46f389621fea35cc13d11e91a66271869882b31ae407040af82b203ca016c02d015d1bc622086b28ddf170450146db960a047c65a46d995e61b64659811916891b6608f811b1605187e272861e8d8708bc1e7864e8d7f015c223854c8d67015c2a646af99363dd4632469f9962322408c8b428d330fa41604697958e05445a744d989b22bdc62d811d191d1a0e1f5839d08451a061288af88cff097c160463f87ea18fa087c10f0d86192233ac66f047903a60748a3c800f00ec02b80068053118401440fd81fa018218fc2e5063d192e1e58df28c87185c2fd861c815f070c743400b80160024057445588f611540988c788c3f092c73a86308c070fe444645fd981a02d45874159800205622f9c24113110b9e05f8d8483df0b9c0f7422d8caa08b22a0c5411a7d02461c880908a1709b428541f9840a07e2073c2e101cd17c61fa8f6281c706b4071417b8cba05ea2f6c4f313d917ae000893a8357091c0d545e19932285a2edc2351b4d17660ae8f428b87090436c45b180022832075c20501d516be32d87588b5310246ec81490641169e20483210c991696204824f04e213ea2cec1a10acd13ee32c818709f5165e138865f1de916561f1889282c3195c0b0456b8c4a3cb22a6c01f1bfe037a0edc44d03b514c62988ee88a9306640d7452b97a604645e1451b8ed2108a28ac65d1de9137e2fe85f103a513563378958899b09144f2862e899736444f044b787c635d2253c5ad0bd112965a18c47016a308224ac3f51ed110d61c8843488d30ff4233c3e30821115e2fe894088930a1c3af85ea8827))))) (q (q (q (ReplayFast.packedGroup 6 0x1ebc3f787f1008236441944167812e16b41b84145812e16b4347871c8283246426981de801b003448141278a0e204206bc2690a0e36a4414407f8caa01fa057c2b10e7901fe39d8941090609f4116849509f2129a006c00d0f9d01de129894a801b00343df40439bf601fc03b8e8a801b010c0fc812701ae003428287371daa15a410c880b0dca0c6c1ef835d05360d2c237400d84a6083470f83f5001a103413e8627017e086437386a90282066c57c85a90e5a28bc046809b07b602dc1a2807b063a1f342c981d51d76080c057414184321b9c34586a90dca1b2c37186d7101a1f840f187b281af0834140812702ce094c70f83f504fa189c12d80bf04321b8c37286e70dd61b2c35486e10282202c09e83b907761ecc121813b0b66065c11f872d145e023405b807b01ae0c720a0c40d04fa189c05f88c8824f003410681270502103c2f2867b0e762504241827d0c4e02fc0a2825102810516140840f0bca19ec4a085a104b61ee440a8f4d13821124244853d07f2208a093c20d001a0a0420785e50cf625042d0873b081a09f4313825b017e049c23387b9102a3ce436782c10f6a139440e412792821cec241840d04fa189c05f84670b9622244768185085a051439688c107060dfc47182bb0635003612d820d0bca0034093880d102a0fe424441278bca0034008818d0f72029412d87b30fc22054093813b0eb618841f18489099a270440586e3077615a426b85b3032e104c2e885cb1265104e5018b6f0a4224ca106c1f908260a042f2840f0a0219e438c884f041914060c681f9082613e476a820d81f6083427bc3df1015083612d89471be9072e12d894281f70fec40b4043910607e402180fb041a0a0439b8593128a059c488882482cf1cdc2c981850396083413e80a5042a059a0e5c5050e5a01cc18d41678a0a1cdc05f850081f7010c40980fb04a6161c32986390e76387c3aa40fb82ce0032021c1f90396094427b827d0c4e0a0405f840f008619ec39d89410906050414080a51516061410a87e301f61e9a021c81500860f8c6e186eb0dc22784406404387c6096c4088dc305821bac26b86e1008621343fd41cb89ee072c40944679b7a0c0447641cb83f2171412d88151b861bac37083e30396119a2e2c40d0c4e096c05f85c10dde171479c881511ea1eca0e5c3f911623a3448d40438dde0e6c396831b0552072c181805b02960c74021852c8b8b36f42e28395117a1b1c75644f7831a07e420784f71025226604d8dfa89ef0cec2d788990cb62a2c217842b085a12cc27b8941032213b47a4831b12660e944be8f770f3713643cd4883882624f449d8281081e220c33c884f03f1220e44181f8927b063449d49398a0e235c49c88229277205c49d83fb1022251c146493b902624f40fc44138826205a0a1c14300b5104e49d8815082625360c6881092771ecc40b893b1029252e2c987191ca619e24a3c2430f6525161ef881e862f1d9418b48dd86f223724a1c489102924fe3dc8f391be9083613e820c927b1994256c3f5095924ee3ad86eb0dc20f8c4a84937823a2ed2499c31b1b920abc398492f8446379a496c73b140617d433d491d82ea3772475c135042d1dc658e8b328ec7339466882ed16251d3e3b1806e8d8705a402e456b98ca33b408f8b168a03272c280856a80e701cc7124187878e0f3c0c386c28b6b32642da443387ca096c62b84330e210d6e0a488a8816319b406a400d8caa02c4129873b06b6148400644a799060c6c72b864c87c303fc72f40858a8602144fd421d831e0f820f1c4a70ee209640f1821d0e9d23266de83030f9a1ce243ac5931d491f361fa859301020ac46e047718ad23d3a3a7ca8703c601ec0cb80d68e9b0fd47a788a90b22149c627438d84a63dac1c645d3881a13bc27f8365189e25044fd86331ce116a61b5874e8b1f0c6c18e82b10606004a1e1c58f09de13fc1e183210afe1d322c7c3f51e9e0d0c45485910a4e16a22bbc58f10e913d627f8f3c888709ec3298f1f088635ec11184f513f6052421b44f58ca615dc6f044438862149c3b8436589de13fc4f8435b8caa0d9427a40b1845a19541ad80b10ba6110a327c6331cc1177e13b8f2886eb193c326836b09060ae42ef83751e090cce20180bd0c460ccc4b545e9840a09fa162c25b03320b143ad45cd833607522daca9f02c502ce2208f7b003e02ca2cfc06f166e047c69b456385fa11fc17b455b8cba3bda291c5c10ded00364a0800d0bbd098e13183b11edd0d6e32a822d11e210ac1ad41ab848211242f4853d035505ae13b865102d607fa221c5cd13e23c0447543f38f9a01f4400435b8a420d6a1bcc3fb04ca16d41bc83b112890f861f985931e19098e13185ad08010de649c809706f107e61f087fe829b167c0fb88c903f1003639d851f0a46250413e80bf0c4e156c2b18443047e00340a649139c4a074a1f0c3e10022244c406400d801a1cb248cc2b90a5a121c2854917849a02b4299819b0402063c78446c185b239da1f0c903081e0354008880d07c206043df43e187c224143c4450182aa1622278c60f0c1a2bba106c2510ca6161c360850109e2083248ac83f1ec103960cd820301ca073473d89aa92270f84488c3f908dd243e12082dc921b0c3c56143798b6a0de2246c26b0919242e1fc891c920b099c246484d864e) (q (ReplayFast.packedGroup 6 0xec06683f709e221a410c86eb0dc208341fe40cb87ea161c12986250c1e182c1d2864f033e06741a280cb019a0f2c18c897d1225032e05f80cb1cda0c5417c409d834e025c0bf840f019e19dc1fa838d09fe13bc312801104f202fc2058ddf1c5210dc04e860f0c1a3afc042804507020c543b8805310d2086437586e1075e039e193888e808b0114687409d881e033c33b83f5071a13bc27f80111bbe10dc2dd81a7012e09e4714840b02fe161c129817d017e193c11980a10c320df404e40a189622ff42408178813b103c33b86250736182c1bb831500ee021647082190dd61b8407d86b880ef125c022c327102100ee0058df901e60752008c1a7012e060c0fc808500220db40d3809704f202fc207803b0e76250439681710a4e0114129824d04a205fc74e80e7081e0e9c671405f982633d47108cc28077069c04b817f060e0214008836d034e025c13c80c5017e0594207809d019a0efc1e583cd00ee1a9c0a3831d0632041c01d87191bf637cc1588e35075613140098d5717422d0c6998c891a9200c4765403b86da103c1d38c4717ea2e845a1803b002e015c034805f0d4901de1b681a7012e17740be831d0632116403b87191be614240a28431059d0276042801106da069c04b840f01421c640f1817d028e3a2404082b1013a0eac6e841e381420214008836d034e025c0c0821502fa1c6420780e7813a0eac671409d84020272050c08500220db406281a7012e059420783a717ea078c050814717422d0c7448057006601a472486fd01cd092e154831a81cf34cc3ab84c505a235240738d1a83c7004403bc077041905161b6840f0756311c68d836f1ab502160fc840f00220db40d38097019e05fc33d8679028a0fd412982790e5a24740f185931daa17c439580850ba605e410a82331e19078e396891d081a094c13c80bf04963a4411f82e703c605c427f864f189e0852125c3f50466067c2ed81790602149c27a89fa841b0ca440541458c4e18943384011819e004203bc71d1ada22bc0a288168023069c04b818300ee0044406420180920a946f9831b05ae0c042158508813b0a946f9831b06021b74284842b089e3d22008c1a7012e09e405f840b002238a405280a3013a051c39c820102fe0854207867b19c508060d38097002205f4207837d02fe080401283ad1b7a0fc42c7808105620c0475a8d9c84030aa418d8e9305f101de03b880c83c705f4396840d07ea094c13c8f4f068616442bf8eff0e9a27ec0058a031bf2122c0bc823302fe085475741878092078a03bc1a7012e103c00883c300ee029440b880b028b0f7c1de4141896e1fe2092c3391da50396217842b0bc5031e1d285f909be25f417c831b05ae00247714097851e09a40a6800d018e24140fc8097041a104a063c269001a05341478193012e07e4106838313c21c7c3b280ab83120d2a04bc24d06da025c1338095120a0ec420085a101ca09b40cd8201018e13ac2858533008e02ac06081cd00021dbc0928eae81cb025c1338095120a0ec420085a107be0f8c0fc836d081e02b40a0866d01ca05140c388dd1255061e131832e828b09c43318c470c9a192c1d54141920a0f8c0a081450e32196413389490d621ddc1b689390fce098c41741458fca098c416414184ce25243588777120a0f7c1f1809506da103c1d38c4701ca19640a089211b16249a0a0c2631c9e236a072c92504c6236204bc1930312025c072838313c21c7c3b2834a81cb0a6438c40978326025c1b883ba812f09341fc814107c6278438f872106ba1d943458145012e1df43c7878b0f2203942b68ee50ef5025e1f189e10e3a1c4c1b6840f074e02b40c38847012e311c14b8c2e830f0fe419a879102ce1e0a0a2c041049609ca0a0c1f9028a1e4c1388627049a0fd432c81871dd605041b284c8828b0db420783a707f202b4224832510b6215c42489e1066a0512224c659188e025c422442d9ae62522209c3e31029031e03d826707f20254063428f851e20321fec13d10310ef64098efd0fc10eee3ca82c70f1d0a3e13483bb03260a3c0a6421d8f5a235c10e87de851f0ef421683e307fa104438e841304da066c100828f102d10b640a801107fa10b443a8ed509ae1fec40b8811064e14fa216c3fd09ee104438e8d6d024e205a1dec1890779104e7b787e0877b1ecc1de826707c60ff43558411011a1c7c32487650082169a1dec011081213ec40a43b98772214a1a5c34b0f1d0eee006878887731464428427390b21d6442a41379bbe196c2e08273026e147c47784370966184a1c1c3e30f250dc61ef878a86971df40208792864b0f8c1ef885685031ebc192813c845b3c5437d421d87c601041938da0831f19b40fc414d9166003410e826903f208340a68839118e0f8c1fe8411045a1c74104826d03360a3c3e4414d83f2083432f818f029a08b210ec26903260872116c77f0f8e128c3dd421d801a09a44628839050208740c4822c843b06241b8834b0336080410e4371869609b40cd820107fa1f043e4887102790d2e3dd8c910f910a0641c828103120d2a140c1f91072103c14088c686971f0c1de87aa850309341fa8659095e169438c863d122e0e9c6238095012622d41b284ea84c702541314269801a399a116c7ab0f860ef43e3420d87ea11a20f1c4ed0e16280a0efc7f30fee) (ReplayFast.packedGroup 6 0x16340638045040a002c0bf80cf019a0204021860d1d0612b4034817f17ea2e8402e869e8087011402181a7012e004401d80c70b1a081404081db081e033c33b86131a9e05fc03980848087069c04b8279007600442c680c7008a081404081db0086002c0bf83470bca094c38c8ed50be213bc2fb81730b0210dc0bf81470026042c577805f01ce01bc5998d2f172a34c4225801702b1021602f80e71a1d02060d38097002200ec06380cd040a05fc067860f0c2212b4034807382fe03b40c340698b2a104403487a2808b069c04b8011007605fc063858d04f20204005804506921cb448e80730c8602142c08a031b8e149c2a08932810b16342df85b90c8a24cc0bc817314fd01ce2c6849300e625f41ab81d280e70c6c0b98072808b069c04b803b00221634040817f018e033c13c840f008a021404e80a103b6190c5fe8f1706b619da042c58d0c3a19dc0838ed4808b069c04b8279007600442c680c70102002c0bf83a1008a027474180a103a63c5c1ab831a8103031415880811ed901160d3809704f200ec008858d018e002c0bf83f1019e103c0228677010a185407280f303a629fc1ab81790916178c36e831a808b069c04b8279007600442c680c700160e840bf83f1081e094c38c8ed50be213bc3278f47008a05cc119819f06ae10dc08980fb1b5a12140bc411395d2042c3af40fb80be039c24b40eb8c1e115a005c3f1056202040058ec106d1017e02f8876819b0fec48540c58336226471c875e810b021406240c7872a049405140c59aba185201dc1f9034e025c0c1803a81170b8c68b40698e4e1bb410c886506f221ba02fc86706f221f2023c3c11cfd00ee00881a7012e09e4207803b095a011c6c7845f14aa1cec4a085250a4e27ec276858b0bf605f4396800b1bf22f6404580c71e923ddc30e80ed0f35011e0d3809702fe069c04b840f017e004401d80470336081471c81bd0b9203ac16b879f00d203140d38097002200ec023819b0b9208140de8e3905ae1e7c0b282d900be1abc0ba814080bf004420781a7012e02fc01d804701d6066c2e48205037a38e416b879f00d212d416c85e512fa29a477d80c70c0a017c67b4069946203ec469806902de0e940e48642818b0e94260858b0c8501a64be82f8808f0044023820b007612b406281a7012e059406681130c2203b46ac8bf519122e845a1844b003e015c01980690d4a01746da869f01c101760b28d9502ea3ddc68d805d1aad044e06681a7012e00440238209041600ec256811301da05140c3c4d91b2a03ea0a2cf390c06104439386ed043221a2076c17d12fa03b40b9831a822700440d38097041600ec25682791c52028c16480ed0f3e03ee0b284d902ea03ec5638b77023e2e9207dc11316962b6c5988b3b01f62d42089c1131a462fec6b08d3d05c60172089c11f178e01bc63a8c9301f70b8402e40ed82fa09e405f81b1037625f40768e910a120c6a066c1a7012e0044023817d041600ec2568279017e162c2bd8609037e070c0da86071d223ad421b8c83019a03ec16c82fb06b2121415140fb804a05bc065c4d90f3d011e0d3809702fe011a051c279028e1ce203bc7a1162d011e0d3809702fa004401d84ad034e025c13c804700ee033471483bf014602140a2809d8466089404e40a3834e025c13c80110076011c03b80cd077e18540c3848b1e32044c4be800f03a501de03b80a3001637e406540a3895a09e405181470e7203ec050811302f215041258bfc81f708cc1128f0680ef187430a837f01ca002c03b4047802200ec023860519c5011e0d3809704f2011c06683f71c5200442b4803b019e12b479c84110e3e1c9c3b286ed03be1ee453284b71c62237a023c1a7012e004401d8165081e0674023808b1b2a044c30d848701f60e9416c814197b6332c5c5805d19e503ee008803b095a0674045861b01f202342b480cf0736050410d80fb127e1fdc3f782810fe5050679c80fb08221c7438f86d70eca205410e81e10281067601d818791a61e7a0a2c1790142044c004800f01973a0c0e9409d88a229ca042c47b0a822ff46ae85290c2e0bd420a40779bf20d8a022c0cf0cee161c1c68ee303a500ee00881a7012e103c067803b008a10340fb81750bbd0116102819b02fa19dc12983f5071a05fc327403b834e025c0be80cf0022103c01d8349008a01dc2a0892c80ef069c04b803b0e5a05fc48e804500220d240be80cf081e01dc6d78e3d010901de00883490e5a069c04b827900ee002c7718df903a616242c586d302f101de1a481d71c7a01ce574879e808b069c04b803b0e5a00440be817f063624740a3897d00e601dc0058187013a0114306876a813b25f46bb81d3010b13c43cf407784f2377c0eb8739056627ea022c2fb05f2183c3008d668077069c04b817d019e004413c840f0cee094c1fa838d09fe05fc01d80450c1a130405082330c9d01160d38097081e033c33b83f5071a027401d8279002205f40bf80cb019e021403b80cd07960c6474f800905a2011203bc00b04263a7c03b41078b0e094c32786190466067c2a185e3091605e201dc1a7012e05fc20780cf0cee0fd41c684ef04a605f4008803b0c1a21ec0cf864e8077103c0d3809704f200440be80cf0cee0fd41c6817f013a032c27f858704a60bec17e8d9f0d6a25f40bc823314fe))) (q (ReplayFast.packedGroup 6 0x2c2548330808b04d426240418082260467440418ad21c8c4c08cea80231dc40088d2905d2340a008c2ed19f900362de859c8017002c3e7800d0302004402e805f010a104c008805f00ba021404b83fb04ca0294006827906f2028c714808d008a1c0c0fc804108220b7406a871f00fe1fdc3b283f106720e54041862e814b1e4c24487848147209c24487f0812f0fec3f287dd04be1222042c085019e1e22042c3fb0c4607e40068085076a1f84132819906f220343c48279014638a404685ab012e09047928eb30b861b8c28980f9027216ca04bc8a70fea0ce41588585072a3c3a042c3fb010a104202ec00d030239aa008c00d0302004402f87ed0826243a008c00d0302004473380a51019004605781f9001a05f402f83fb012e01742c2817f05221fb41208f251d661b8c37585131ada1b840a48ed7075e1684738881100221e7c29d87b3074221ec06c8c8480bb010402e40af801a0604057805f07f6399c05287f104be206447987f0815f00340c0805f010a0832055c5a305fd020e2b48082801b00343df407f8e4e1bb479287ef02021fda006c07f019e02ac0fc805f07f601fc00680af0fda09040e58097101a3c84409828b014a1f82057c3fb010a04f44054085810a1c9a055c07f019e017c03f800d024e1de4042c6ed01c901fe3c487bf00fe0f8c04280ab0f9e09240c985990fd902ae04287cf00fe017c04280af10160f8c24681f904922044093880d015613f40088773072a0c5a057c3e302020b1c466407f80fe20540fc840f016101fe02f807f015e0214020852f1022049c40687cf0a321ddc3bc86e10dda24543f683af00220e4c6ab829719b902be03f80851e6a02543588cbf0eee146406b87d5105608e42f987f280ff13dc163881080bf010440b4043814e0e22020c00b0f9e01040c180428083017c0fc8043028e02dc02080af017a20340fc807f072a0ce407540bd8082031c02f40af808601fc0fc8443008205f405e405f808601fc0fc84431029010e03f81f9016e010c080880b015e017c40640af84fa103405f8627015d017e020804307f2039c3df4043902a02dc02081f900fe18b444982751bd2017c02183fc815f170405786ee817b3ce440a8101103a187c3da40af9b7a0e541808ead090a392a03fc813017a02dc07681f900fe0104062881103f23d3440680af07260042062c0bd016e03b4020862d00be1cb41fc81f9043211bc37183b10e26059c06287e0815f103405f8627067236f42bb830106060c840578a031d5a3dcc242857c81db0104405824100fa15c407683b7069a11e4388404180821fb2076c3df048204f46fa871f04361b440d740bd817a204a075c0bf0812189c6de80af1ee6368c03d8569084d031e1f18910817b20540208eed0eda1bb410c87ec816f399c020c181008202143e74041808202dc39a81f8816f07e402084fb0812203402081f90cb2093c31e84d7109e1e243df80bd120a099c1d989490f661ab4799824702761b2c34281a902a5010604287cf008202dc2cb880c816f033c40a80ab902611143c44041819e20541f189e1032620541f180b70e3e1d9402080ab03121eaa055c71f0eca064c48280aa816f1f0c482878e81432fb45d7836f17c1026e6f982a507420c042bc8f7280bf07e40068de913c20ed41d983af018e017c2068815041a1efc008827504b60a944098f61019a1b8c37286e70f661b34354868b02760b1434281ab0fc2065c2d08f11128205ac046809b016e028403d86331ed9017e0068241018e0fe402f40e784b61222066c5050635031e04b8810818b174c788809b0141025e04b80c5018e0f8c00580cd0306053448280ea819b025c06283f9018e0f8c208871d1ae2002c7ad8780818f031c066809700161f62063c097018a031c00580e701da064c46540ed812e03141f1800b091a03ae0c9884081cf0fe41f184110e3a35c40058f5b1db6210a063c097018a002c0fc80c70f021f6c3ec848d09f23d941ef87d0818f002c3c087db1c9e1f5a062c0970306003204bc1931cce033c062824907c60fe4208871f0eca18bc2b4863109ae031c0d381f906da103c073865b0b5e0cec0c884b3012e083c4ed84630c3a0abc1d240e7818a0f8c1fc84110e4e1bb426587f51ec2096c0c187c4818f03141f180e70326031c1fc84110e4e1bb42468f250f09039e06780c507c60fe420887270dda060c07287f9115a3d82072cf250fd903563fa82dd105d03160628815019b07e4336807f1ccd031606281f901aa064c06640d5818a0fe4120881503f23c840c188ad09ee37d2066c1a70fee228c790866503221ebc04387ef012e1cfc3cc40c78ff217cc3ca40c580ba063c41688311c9e033c3c9405d80ba1fe4062882e80bb031c02e87f4818f0cdc3f640c58bca017202fc05f0f7d02861f8858e813b00043b74097831a3b7a034c25d00d102160d3809680cb0efc467404b822e012a031c0650006018a040c3b9107101ce2a48a6480d309ac13388b880bb017440b405f851a205a02ec337102501160cc85aa80870fe4406403b81fe12f2008c3270ff5002e005840f01aa069c0c080968017069c04b817d0016069c0c18096801707e40d380970022033c01d858d04f202fc20780450016189c1a48daf01d605c474b83671ea238d46e4400b834e025c13c803b0022) (q (ReplayFast.packedGroup 6 0x41c43982ed1a45009e2628a47060e053c01380eb828e041c0458872804f131452380f902de009c090808b023e07b468f40cd9662047c691405182fa063404183ed01de0104068818503121e7c0b980a9019a101c2628a4701f20c1c0288e2d0b0603ac013811f027d03ae037811f199d01460ba8d0f00a103360c4817d030a0634041804101a21e7c0b980a9098a291c07c83ed060e04f420d867304aa033428280eb063a00241e88e7302220454232853302de04ec0bac05102e30b8459e416f8a5e167c68781ec827713145238307004e0b8c07d813a827b14bc7bb813d02de07b40b880fb1a8102a62628a4707da106421083a9004a15ac10b86f5042a079405481e904a20e3c1e883d51bfa0c720b9ca4707da0c1c16c814905f61084077813d02de05c407d806f023e34f20b8cbfb023e2f1a0b7c47108d6358209ecb3b16962b6c09e8b5082d7144408741499bde1cbc086c2a71c8103be08684870a5a134418e40ed9ca22e5c5f5805500ae03f2033c4211a790106183808301a206340c2817d0312053c07684c50082291c0338873020203bc083814902c32b4c1708ad6829305245628af10d662cf4225835516910526170806f0de22b02083cb29157e2b443788aea81df0404077814701160bb4083835518de2f94359844b1a41051e0378d1117c21bc45c740ef81de0b8c1728bea81df03bc171887281df01bc0778b970d661134225887319fe34e41aa8d0e80cf291c2628307029e019c03781470036047c5cb8ccf1a222fac02b86f50152018469d8c3b0d36381411b414781f2131459a8051093e127448f4067948e03e4262802700ce160c37a80a9012204ec56b8ad105c2014209dc11f17f22ec45f2836f05c623da033c067148e03e42628307029e04ec00d811f027e2e445298cc714a2347c02b8217042a07940f4806104a208fc35081570e82111c68e413f898a0b8c07d88fb11f211c423a84170dea357a09dc12100a20b8459e813988422d2a090cb29165a14ec10f805080cf0dac08684871265014647d88e111f2086424d8120804f291c262805115d62b2457882e1004e126c47d4051948e1314183814f00ce10845e38c7505c60142033ca470e9e04e45df805182d603ec42588f911761c1c248805100ce1a740308b708273291c63640fb806639bc0b54041831a061404180ed098a010426c842115dd039e57380a515d5030658080a51651010e0378ca71d922bf2020c18d030a020c07684c502860fb418380d102fa06240208c8306360c74452813b055e0f441ec83010086095401081610e561084297821719ba223c0f68cd30a721d8a021c13b029e21cc0738217042a010c339842306aa0d5c0a34043898a03040a480430426343c3a7808b01f60b8459340fb820e2b5c35f8b4481170bb404540e78276131409c80c101ce03ec3a1865081f70c846a740e78a8e343c09f82ed198d030621080e6808306340c2808301da13141838189029e057c4398041046a380c03880c1149a0d541ab81d5042e05ba020c189031a14140c2808301da00940be887309e6140c26280fb0082085409c822b07da101c0b8801108420dd20b8c31306a60c541a881d303490106115819b042e157c09c89f1040e108402041398ce6335c67682ed162d03ee0c4818d0a0a061404180ed004a057c0ab80d1047e03ec13b867310d210d409c40fb82be06240c68185010603b40128157047e05f40688873098a03ec13f8101080e0ac418983151b7a0cf40b6c0ad009a1d72076c39d054a03b40ed40fb82be055c04180d1031a06140be818910e61314012823f04fe05b418980110722108407d416d810605f40c480d102be055c0c68505004a08fc13f8407030a131410a84f30a060fb436a835f0ac205b41ed834f008301043d340c189e6140c183818d030a06240a78235045e03041ec8e031be6079c158875d02e208540b74171809207fc4428d4e82df26444b98a1f0de2273a089c2450225048609086e882d70b8c05140b987460e640f682a100a6025405c894882cf017c78d86f682cb2a4c0acce3300be2d32085c8fd0215054e7828748829b0514339414984ee27c444581fa828f09442e64145842a1a0410b4141823e331a09fc2e3156104f629d80268277088467041018202125c0f781d080572a7c0ea8459005504e63d187a907a61dea093ccc119a20c345c4412585ea17ba074c0e90139044e250813e8217227444d8935112d041e56282e31721040624b810105d20b6c5944101963e0b8c67d40fb89b630ac28e40f39aca358429e8d4081db158c6e582fc81d73a7c15b8d770c7d039e1ba89f1040d0396466807d1039036612f8eee81af0fbc14240d58416186a067c49b07fe0862063c7b109ca201a062c7b70526200a05fc2fb1d1604ca05ec07b00ed00ae01582bc815f0ba405740b788e200e4161400b8016206a058c00b03b9009e0058026815f002c25540a58016390a051c00b0655025e0058330810b002c3e940838016203a021c5d5008501fe314862b086d017e068807f02f612d402f876909720e8c069870f07ba020c0428833107a20ec41b883504b21c52042c8c7116e09744618715117d020e3b484b900fe0e8c38780d30f121ffc40a881104ce0f7427182c10fd901fe1d1829e80bf197402f827b040d017e3cb8ef080bb) (ReplayFast.packedGroup 6 0x53c01b841b0bea068c01c81d90b3a0f4436a81e700a22aa402e8cc900c635ac01a8d4280c711d404480fb187d01765978ae501122d4a028c051165e2ce40528b0680a3014400d806f014a31ca028ccab197a328c020c47501f500e629785ed10f6053c38b803903ce0aa4798816c80733274634801b164100de1f684230c2e0f3c641823b0b8e055c0af8f58801b181c00640318ad200c4006c60d0d12108c1e48a7b001a083a018c03118c100d623880fa8063038c35b86df01463332002c08300321ca42f283ed031a06140be8189029e00140188a4703ce11fc013831b0daa026c44482d907460f441e58557084618342fa85ff14f6021c5668037007200d45dc801b179100e65d5801b175900de5e2801b17a900d634381ad176d00c60c4817d030a06340418019000a1ca41f6814f00620c6c36a85030796015401a85f50bf2108a01ac31b1d4200dc1cf83a3025600d45698ad115b22b3c16d81ec806b0c1c01a403787960c6c1f6830705ee108c09585ff1ee62b5401ac041006d00c60be8185031a020c00c800500622b540928ada806305f40c68185010600640c480d1000a114c02a852f0bda1ca40a183ed060e053c028805d07460a9425882a910f6155c01885bd0bea16ec38b827f015a108c0268c830026055c0af8f268063179401b87171b9a2aa40ec803107162f8c297803517fe02245d9403588e20a8401a80a0806f00dc00d80a900dd00de5e68bd7179611d401c80359cde028a00dc01b023200d401b86930d2221a46da86bd01be036c212844b0e0603dc039810280bb14bc43984c103da1204295405582b2059a028c05117c604945f3405185c62fa40928bee80830b64183831b0256010417182df17bd01065dd8bcb17c2071c5ee402783ce19f418d4005860e053c013806f15a62d6c5f5801b023e11042a680df000a1aec0fe805505b22fa41728399028e084c6a78a470131009e1f68307029e009c52380ef0082014456b8ad90a7623e41d182fa80a3017402880b717ed014601c8051023e2f0c29d80b080a311dc028405d97ca2eec5ac811f012d010602082ed05c62f92020c16115a1009e013804115aa108456d404185da2fc42108bfa804f03e4183814f00a2009c5658bd1012e2d5a013c0f90bca053c020802680a317945e0805d0a762f0c5e3865d0a5d0106183814f003600d43498db51ba601d2013cac9156a02cc56b4019860e020c0c68185029e009c02882d9008200645698acb15922ad400f806301f22b5c0368dd280c72b4c18380f5014a2b4200cc041030a0634041802700a20b64183814f003201bc5e6806316b500660208083030a06340138051020e0b64183814f003203d4719879f015204645e58bd3016f042c05b40a9976a02945dd401981f201d400c8b5716aa00d400d80f08033025c5da80371da2006434a4097802e11046e9854d0d760014763407597a22d7c5e08063806a1a4c34e80628083020c0c4817d030a0634020802700a2041c16c8307029e037404b80750182039c05482fa81cf12fc719846501f603ac00d80e701fa2de475b8b9281d731c408a8c5081cf006c08c8b7900ae0412060c03300de394406084bf1c66039c08c8c9f16f632a402b822d1805039e02a86931b6a037c06d844b034e23ac2cd8cd480eb025c019818902fa06140c680830082009c02880dd05b20c1c0a780f500ea030602180ec80eb0fb403a82d9060e053c07381570a0a03040a78b7f13fe03f4574814d09b1039e16c8307018232cc65a85391021030608a8ba3191a046407e4097830a1e7c0418185031a009c028810705b2025c0218afd158203d47198b250d862cda04bc18902fa06140c680830082009c02880dd01ce041c16c8307029e04340608957158a2c044aa8ae900ae007c01e8217042a01840ec80970d362d1c35e847301d504360be8185031a020c0138051020e0b6418380f51c6604340528b2d022b05a43df410d95f62c14601810b9c32028a083c503021903d60c6818501e9039e0c2818d0106009c02882d9060e01bc57880e701eb11fc0f384bf0a060c6a06ec2d907da0c1c0a7848f0006008c57486f90086085c10a81a702162b9c2f580e70ece2bd45498097833614bc1b5848504ee2842011c307004601bc5738ab901ce015c3518af500eb2a4c1b58701090a1cc418e402388821acc560806d01be037401181a7010e2ada036c6b700331b7c051400385b20c1c0a78033020e000c220806c80070b64183814f00de05dc07e8b6b16d20a9c154846d000603ec5b64003829e0c1c07e896f07da025c00180190d462d845ba807504520dac2428879086d025e07a8eb70d2a2dd436f8701012e14f45b940fd8066015c00b80fd1da1041e2478043023e04740838b688217046c55d8057003e37fc708410780ae005c082c0610d3a1c1c05140f981f22b5c5e88119178103e607c8acb02362b2207cc11f126d03ae0b4810481332f345f58baf17da110404c40cd821621aa028c4c500a202a621080ca80a31314577879e804f010404183ed060e03440c6818502fa06240a78a4701de0144013840702d638b421080a9098a033462e81411615033626280ea8153052417d402787da03bc523802702920bec2108c751a46345469380cd0a76223a013c3ed01de291c183814f098a009c21080a9028e)))) (q (q (ReplayFast.packedGroup 6 0x52c02d4063870e173c2ae8ef90606029a030c5fd185d004600882fd0ff501763fd84c50021015619187fa80a70c3c65c405184a619ac66f404d81a2020a020c0530ff5009e17d80270ff500e60938b8106162e0a01bc2f902021fea01ac29d0ff500c66ac8d490bce356a017c3c11ee100b6202851a8017002c042401984be0062014c66b04c1008e4668023125215cc49040279a1e022c0b88b26804715bc2b8892280430fbc041401b88e61b1200cc24308520a1a006c4ff0e190006006894d0002020c068817d03121fb43ff80190226205200cc77f0f26096c34c400d929a020c068817d0312003432b87ed0f121efc2988816801b06143cf825501060fbc31d856901a206240108157129a00040c681850032101421a842307320e5c26285b50036033c402881f0ffa014c24e800c80371fac3fa87ef0fd2126c21e401983121fb40c4808301a2253412a83ef0c7615a400c801b101a007e12e842c80371e1406787908033095404183ef0c7615a40688189000205f463d8e7900321e143c3877f0f1a1e04219878a803300643de87eb0f961fc43f782671b250066406898904821f3a006c29d163d00166728ccf061e2e1a001cc4b169602d461240018032003404183ed0006057418e830107b20f440c2831b1cfa320c0ad81550002050c068818d02fa062400284230046006c00f80290b6206c40a282150a5e07ac09780791b7e013417781ed01e623e200fc15d063a0c041ec8e7d02aa007c29780ef05721a0446980ad00ee22446b184c6803f213c183801f004e234c5ed8a47162e335c67980351995009e43982a50199001600c808307da000c0ae831d06020f6418d8461030a39f40aa814301a206340be8189084200c412b8037000a009c01686471022007e669801f19de14f4673402d8ce609fc2e3802e804f009c2f48672804f19740a24005831205f40c2818d01060344001815d06360fb418e8301003210840a18e7d0062095c01b8155005a00143238cdd1022007e66980270a763392002ce7d005a11842978673000a15ec00f8436806f39f40ae87371daa0a7c454802d0bb214bc00fcebf003d00c618083d907a211840ad8155000203a4511823f036e10dc0dc8f51017e0b342ec402f8ce609fc1028618804f14e4669402387da108c21a83970bb1006e1d180048033003404183ed0006057418e830107b20f4418d8461030a39f464180d1031a05f40c4803703ce006425f84c508fa0bd4756801b0e6e0a7c01681b9013a095c00fccdd0102239c21682a08037020c1f6800302ba320c18d818d030a05f4068831d07a20c040068019098a0bd421181e708c212fc23e8ead006e0f6473e8155031219cc3408145102202b4666801b0f12024c04a88d4803730c429c8c328033118473e80190de6130200cc3a310f6108c0cf857b0e9500360c2879f030a000c0ae831b1cfa0b64099872b01060fb418e830119060554068818d02fa062400682d902660f4423080d1098a11540f380550aea1c141cf83851ea201ec0298b410102239c21f82a0801b0b641ec8005001a05140298b1708422c3a006c67300a62cec5a78b4b0a7a2042002c13307b2118473e8705073e3d4438781c1036e18642e3827e8007020c068818d030a05f40c4814f0032001400680031022006c3cf849d003e014c59a401f893a14bc16c83070046020429c8069005e00940298ac515e22d145a58b110172015c00f80c3083600440308b49062624c43508ae10d76038a011cc8d168e046417186db148e347a00dc4070cba05ec087879f0cba1362001c00d000a020c00c80d1031a06140be8189000621cc47c801b080e19740bd810f09b1006e42588e1117614c447f400387da1d841d182fb05fa291c1528aef0a5e0fb4183814f111e010400d80030045006e5a380fd174500360028083003206340c2817d0312006c16c800c803700dc18380d10aea009c018801b00721e7a020c8610a32225201cc6f700720204034805301722c3c3068f76807300e40378af505c631c201cc0391682184458a4039823232841718ca88037006c439403782ca14ba00dc6f703da006a018c48102561304229831a8037006c0188119194232a40208cba80630144596401b95ea0174638400d810600641f68307031a06140be8189029e017c1d181070a5e17b443d800d00360a6c17b8a4718c21bfc096401b803212c404d808302fa063402f852f0bda21ec0c4818507da0e8c083800d0072021c00283070062006c2ff84230796018a00dc031003212c404d808302fa063402f852f0bda21ec0c4818507da0e8c083800d0072021c03f872901a2053c01b841b00da08cc11a81a10aca1c5c00d8223062a058a00dcc0715ba006c600406d803206240be808301a2017c1d18107096201fc0c6852f0bda06141f6887b001a00dc2fa809b0072021c00283070ace0f44031c6d503ce302456f8c0b006a303a01cc251033e15ec0e74031831206140c6808307da00641d1810702fa017c29785ed10f60034258809b000a1ca4183814f006200e42ff842307961b540f380bd1552018c5988c7500363252031c52f161e017400d8c9680bb01bc052803518b1014658280a5166d00e60c48185031a020c1f680190746041c0be805f0a5e17b443d800d0aae12c404d807f000a1ca42f2830701a2) (q (ReplayFast.packedGroup 6 0xe429d8c1f016a311201ccc1d016a310a01bc2f10a762d02018c13507c10096008868d07c1008e0018083080a256401183ef000214340188d508047000c11e8082803b10d4041400b8eca1c6c3d94005993200ec0084003800a000c408400581060e641cb80050322027410b80830842002a002c08307320014028881301060e640c1839100a600660268815101624d412e80928017015c58b8cd700f201d46658dd519d9001604184210106000400e80190a1a0fbc07f8397073200ec04e8025001600141c8803706f60df4011821704222e9c094892f1bed008e01b837d0092017c0e284cf06e601c44d3807500cd006600e800b000a020c1cc8391072e02740008191030615442a78215042e00640cd803712120dec1be8a47125e07fc1188373099e008c31d81f3006e00d652380ca8047066c0c881830a9e00dc52381ff04ae15440008e5b0a1e116c631807b0046340459d80851a79008e00084d9012a251c05d80750102342200ec00b000a007404183990006008c09a803706fa0dec094809d006a08442108d9a806b0fbc49784211b31008e04e8083042e366c335809700d90076011800b000a000c041839907220e5c04e842100aa08543a280390fde00d400e8d0d061e340201cc0830842013400089470072060c41f82830dca1d9402e80350f661c6c3d4804116450176000894705061b943b2808310420fa4160801d1ade0c440c540558106000c1cc8391009a06440bf881300aa23f440e89351055015604e87f28047020c0018907013a06441cb8183009a0004011848f0bde1fac48088ab128e0a0c3ce86e900821b2434b81228047020c001890703220e641cb879d100a010403981388017000c0418391072e375c09982b7056a0024215800b120e06440c181110f3a108426c400b81060e5c1c882b51932001400581331d52069c2158439056e00540048dd700060004011805500de017402080b501c236d43998077063e2e5c0358d3480ef02a40358b6506fa2e3a035c1510f6501762108b3a80ab020c1cb805500ea01dc1698abf061e2caa02ac083072e017403c80b5084201541be8d2280ab2d9c1878c488047020c1cb84211836008c03a8b63061e308a011cab7061e2b8a005c083072e0e440018399013a085c0c8800b072e0e4415a845d1d520e6420e84210c6e008c61440058006020c1cc8391072e01ac6eb8f411d520adc15a8c99001210ac22e807d000a0224586836100fe0152044c075157a0c3c589407d920e06440c181110096204c440886300fa15c4608406b81060e5c044405586fa331201ec6d5099e01aa001c083072e0e4404e853500aa01b4001809108420c1c0418399013a14d402a806d000604d404d870904de11945ed8b1719ae00f4665409b8a6a01540418397013a01b4001813500ad024609a80831bae02262108057962e330c0408cd68007020c1cc809d0a6a0154036811710260e5c032842117f62e945a58d3d19da015c0408079025234246918cb706fa1a8c0018d611526265a033c03706fa019c05a8c1501023062033cc3b010230da02ac083073214d4041839702fe13143cf8083072e108402080888073131401c87a5008220a40398b4a80730c1c0008083102614d402a8dd70076011401c405580aa01940338090812b064404e886881271e44049877e80a702743f6401f813a1fb400f809480871ecc27487ea803b2b1c5cc8ba9003a2e3201cc12700a600e2018c0c50f66139c063400b87e6002c6eb8c99008600c402085370002026c3d9819101ca139c2108d2a8137002c03a8421013500c60218c9907e6002c210803080870fcc64c82b50856029405680e50326375c2aa82b7001211840058191030614dc3a980410ab21b640218217061e01dc01883990e4a2afa056c055167602d403f8c411a660b5468a40a99a56344c16a8c3c814b32646eb83f300ba010429b819101ca015469e409b973635141878d2880bb026c5a240319666243459f40219bae34cc683808116850066041841f083a00641028203014a004402e847f0a6a130c2278b431a66341c00e8d508033020c20f8745083a034c1f683eb00420efc1e08dd7056a11842f08de31e82117401382050406006426c8ec51b65006600c803103e2129200cc887113e228442f801910d902961df83c11c5e0e12044c089169500be21a802f080a0c5464c40a388e6006c0b48746813f0fac04f40a18cd2027e49a8800813b034c041409b966a0c3c562409980e6154c59e40978306204204ac04d0f11024e12d8934812301540328d288117202c40989351029022624e87fa810b0bac3fd408185d21fea03fc2e50ff501e617187fa80ef0b843fd407585da1fea039c49f0ff5019624c87fa807b0b8c07d401d803a02ba00dc03d0035017e01088f080a30144041404981ae020a003c531000e0322016c08307321974204842300be020c2918399081217041e083ed111a0e14024802d0d8d017e0418515045e156c291865d0812170414a83eb01220ce45498152805b020c32e85c10732017c30982f3087605ec0328597005a39141078f5f0975019604184090b8219740bd8399087601cc032842280e717042cb865d0732156c09b851504560884036820b01aa04c40e6406d80020652034c09f1bf5016e3ba82d700c610dc18083410026) (ReplayFast.packedGroup 5 0xb2c009804b10fe21a410c800b0dc9004e10b821500d2004c18284370b9e160200bc0150006020c00281830322000400b866f09720044013897d0069005e0038003010600140148183013a000400b801d003220b427487b2803b001400180830052000404e8007002e201c402804d000a060c48080030106101404f84230cc2028200bc04311d100560018015003a008400b401b80ea00e200bc005000e135c00a8555003a000c00882b700121b1c0134015800a06440c180030aa6009c5238001002225f40038aef001b00140c881830006154c0138a470a9614d4000803f001a005403a801715a900565f880a3195900360138a47002225f45ca8ca500de2fa40b4815110b9001e0018083080a00140c181910002003421185510aa60044013897d148e001a005c00b0f5100360018083000a0f141e383eb083e00342a2854f002200bc54f8751002a00140c881830006009c523803f00362fa45ae8ad517e22f3c79d8bbe80372bbc00b80330d821a4435e801b16fa32b46528ecb18a9005e5618f8315fd0036041841f00063542003c6d90f3d00160418023083e003419c8017005a0014408809d0002001c4054017800a027440588130fda08643728a27102900360068001013a00143ff87ed04321b940058814801b02740028023001a19cc0418003080a0004015801708a609bc1c282270642286c18081f4802f01340298789000620440028001013a020c4098023005619cc313840504ba1ecc40a808b09ca0a940128065002d00ae008803d06350036016808300061014026809d00021e243d987ed102e0cb414440078f6620543f6881709ca0f9c33f4005813a1fb404180230056000c20280050cae20440268001128e08643718d71000e02346b68789102e14c42018c911dce03644b587bf0fc2144c2d0833f008e361c084800c8057020c01186671025005e53b8314800b001404e87ed0106008c19c8657102e020c10c86e300061014026896b0f11001600287ff07ca202a002c0050056005c002802b0002013440880830046195c3338003080a22ac402880909ba13843c382190dc635b406483331dce190402c8517015500ae000881109ce1eca00bc09d11c9001602980830046195c0018405009a001400b402580ca336c0228d44802f205c3ff82190dc61e241998d2b06122e72002c083004608643718d710cae00140468007809a1e247708816800b020c01186570002199c001863518be20440268031010e00145c28c2f161e005c3c48817011e001a002c005036600ac01240318106008c32b800101fe36c43338003000a204403088d1004a00c401382bf006e))) (q (ReplayFast.packedGroup 3 0x2740038215001e002416985d71b060044409800d1a9a013c2f38d44802300140418003080a00044ac84d50025003e0018083080a001400084d5032202740038215001625642a980270aa20c6c1f685b70576029c21582d3001e2344008800d0027010404c88128023006c59f400b8002020c00283ed000610144ac8551063a0c041ec831b0b6e011c26a8191013a2a5c15782b1000e085403180a7086e175c1c44007800a06440c180830006101400089590aa6009c52385510636012c0068cda8003000c0418405000a00a40c18191013a000400384d7002a005c1f586830cea152c2a98011004e3afc15582ad148e) (q (ReplayFast.packedGroup 1 0x13542a88553063a0c6c01383d907ae291c0038f03054e3afc165805b042a012c3cf40078016020c0028003080a00044ac8553004e154401484d50322) (ReplayFast.packedGroup 0 0x7c406809d0106101400180050322060c00083ed12b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22789 : (runProg 6 (evenMask 217) (s22789,get4 s22789 0) p22789).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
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
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h28 h39 h44 h64 h72 h76 h78 h80 h88 h103
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4157 u14 14) u39 39) u78 78) u103 103)
  have u81 := (R (R (R (R Z4158 u14 14) u39 39) u78 78) u103 103)
  have u33 := (R (R (R (R Z4159 u14 14) u39 39) u78 78) u103 103)
  have u97 := (R (R (R (R Z4160 u14 14) u39 39) u78 78) u103 103)
  have good : Claims4 f s22789 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5158 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1440,Z6428,Z1440,Z1440⟩,⟨(R u45 Z2395 45),Z7205,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3090⟩,⟨⟨Z505,Z5383,Z505,Z505⟩,⟨Z1606,(R Z6640 u44 44),Z1606,Z1606⟩,⟨(R u113 Z2605 113),(R Z7544 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3319⟩,⟨⟨(R Z959 u17 17),Z5785,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u109 Z1905 109),(R Z6812 u68 68),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2778,(R (R Z7747 u64 64) u104 104),Z2778,Z2778⟩,Z3651⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),(R Z6082 u70 70),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z2230,(R (R Z6982 u28 28) u70 70),Z2230,Z2230⟩,Z2982,(R (R Z5060 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5176 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1484 93),(R Z6512 u28 28),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2480 80),(R (R Z7277 u44 44) u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z555,Z5416,Z555,Z555⟩,⟨(R Z1735 u33 33),(R Z6686 u64 64),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2649,Z7601,Z2649,Z2649⟩,Z3378⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z5847,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z6845 u68 68),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2818,Z7784,Z2818,Z2818⟩,Z3760⟩,⟨⟨(R u93 Z1293 93),(R (R Z6168 u64 64) u71 71),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2282,(R (R (R Z7021 u44 44) u64 64) u70 70),Z2282,Z2282⟩,Z2999,(R (R Z5081 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5236,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1501 29),Z6556,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2526 49),(R (R Z7376 u64 64) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5560 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R (R Z6723 u68 68) u70 70) u104 104),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2677,(R Z7692 u28 28),Z2677,Z2677⟩,Z3501⟩,⟨⟨(R u93 Z1070 93),(R (R Z5986 u28 28) u68 68),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2122 109),(R (R Z6865 u44 44) u68 68),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2867,(R (R Z7814 u64 64) u104 104),Z2867,Z2867⟩,Z3816⟩,⟨⟨Z1347,(R Z6266 u44 44),Z1347,Z1347⟩,⟨(R u109 Z2314 109),(R Z7089 u71 71),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3031,(R (R Z5108 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z5332 u39 39) u103 103),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1564 29),(R (R Z6602 u44 44) u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2558 113),(R (R Z7515 u28 28) u44 44),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3298⟩,⟨⟨(R Z907 u17 17),(R (R Z5709 u39 39) u103 103),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1824,(R Z6758 u68 68),Z1824,Z1824⟩,⟨Z2747,(R (R Z7716 u28 28) u44 44),Z2747,Z2747⟩,Z3613⟩,⟨⟨Z1139,(R Z6020 u68 68),Z1139,Z1139⟩,⟨Z2183,(R Z6903 u70 70),Z2183,Z2183⟩,⟨(R u113 Z2933 113),(R Z7839 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3866⟩,⟨⟨(R Z1381 u28 28),Z6382,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2331 45),(R (R Z7137 u71 71) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3050,(R (R (R (R Z5130 u14 14) u39 39) u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5164 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1452,Z6440,Z1452,Z1452⟩,⟨(R u109 Z2420 109),(R Z7239 u28 28),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3094⟩,⟨⟨(R Z509 u76 76),Z5388,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6656,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2615 113),(R (R Z7551 u44 44) u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3327⟩,⟨⟨Z980,(R (R Z5793 u39 39) u103 103),Z980,Z980⟩,⟨Z1928,(R (R Z6817 u64 64) u68 68),Z1928,Z1928⟩,⟨Z2782,(R Z7758 u64 64),Z2782,Z2782⟩,Z3691⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),(R (R Z6098 u64 64) u70 70),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z2238,(R (R Z6987 u28 28) u70 70),Z2238,Z2238⟩,Z2986,(R (R (R (R Z5065 u14 14) u39 39) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5187 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1488 93),(R Z6520 u28 28),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7291 u64 64),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z559 u76 76),Z5472,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1751,(R Z6698 u64 64),Z1751,Z1751⟩,⟨Z2653,(R Z7608 u104 104),Z2653,Z2653⟩,Z3434⟩,⟨⟨(R u88 Z1020 88),Z5869,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z2051 u39 39),(R Z6850 u68 68),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2834 u103 103),(R (R Z7797 u44 44) u104 104),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3765⟩,⟨⟨Z1315,(R Z6204 u104 104),Z1315,Z1315⟩,⟨(R Z2292 u76 76),(R (R Z7030 u64 64) u70 70),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3005,(R (R Z5086 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5256,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1507 29),(R Z6568 u64 64),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2530 49),Z7383,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3258⟩,⟨⟨(R Z748 u16 16),(R (R Z5565 u39 39) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1799,(R (R Z6734 u68 68) u71 71),Z1799,Z1799⟩,⟨Z2681,(R Z7702 u28 28),Z2681,Z2681⟩,Z3512⟩,⟨⟨(R u93 Z1083 93),(R Z5994 u68 68),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2156,(R Z6871 u68 68),Z2156,Z2156⟩,⟨(R u88 Z2873 88),(R (R Z7822 u44 44) u64 64),(R u88 Z2873 88),(R u88 Z2873 88)⟩,Z3826⟩,⟨⟨Z1351,(R Z6292 u64 64),Z1351,Z1351⟩,⟨(R u109 Z2318 109),(R Z7097 u71 71),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3035,(R (R Z5114 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z321 u8 8),(R (R Z5365 u39 39) u103 103),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1568 29),(R Z6610 u104 104),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2577 49),Z7528,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3303⟩,⟨⟨Z926,(R (R Z5730 u39 39) u103 103),Z926,Z926⟩,⟨Z1831,(R (R Z6795 u28 28) u68 68),Z1831,Z1831⟩,⟨Z2754,(R Z7720 u28 28),Z2754,Z2754⟩,Z3617⟩,⟨⟨Z1167,(R (R Z6032 u70 70) u71 71),Z1167,Z1167⟩,⟨Z2187,(R Z6946 u70 70),Z2187,Z2187⟩,⟨Z2946,(R Z7848 u64 64),Z2946,Z2946⟩,Z3876⟩,⟨⟨Z1391,Z6392,Z1391,Z1391⟩,⟨(R u45 Z2337 45),(R (R (R Z7145 u44 44) u71 71) u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R Z5138 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5168 u14 14) u39 39) u78 78) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1462 u76 76),(R Z6494 u28 28),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z7245 u28 28),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3098⟩,⟨⟨(R u12 Z516 12),(R (R Z5394 u39 39) u103 103),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u88 Z1643 88),Z6668,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2635,Z7559,Z2635,Z2635⟩,Z3351⟩,⟨⟨(R Z985 u81 81),Z5811,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1943,(R (R Z6833 u28 28) u68 68),Z1943,Z1943⟩,⟨Z2786,(R Z7770 u104 104),Z2786,Z2786⟩,Z3715⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),(R (R Z6126 u28 28) u71 71),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z2269,(R Z7003 u70 70),Z2269,Z2269⟩,Z2990,(R (R Z5070 u14 14) u78 78)⟩⟩,⟨⟨⟨Z88,(R (R Z5192 u14 14) u78 78),Z88,Z88⟩,⟨(R u93 Z1492 93),(R (R Z6532 u28 28) u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2511 113),(R Z7348 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z563 u76 76),(R (R Z5482 u39 39) u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1756,(R Z6710 u64 64),Z1756,Z1756⟩,⟨Z2662,(R (R Z7617 u44 44) u64 64),Z2662,Z2662⟩,Z3465⟩,⟨⟨(R u88 Z1028 88),(R (R Z5954 u68 68) u70 70),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z2056 u8 8),(R (R Z6855 u64 64) u68 68),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R Z2838 u103 103),(R (R Z7801 u44 44) u104 104),(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z3793⟩,⟨⟨Z1335,Z6214,Z1335,Z1335⟩,⟨(R u45 Z2298 45),(R Z7062 u71 71),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3012,(R (R Z5093 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R Z5288 u39 39) u103 103),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u93 Z1531 93),Z6578,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2550 113),Z7492,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3263⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5671,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z6739 u68 68) u71 71),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2719 113),(R (R Z7707 u28 28) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3564⟩,⟨⟨Z1114,(R (R Z6002 u44 44) u68 68),Z1114,Z1114⟩,⟨Z2170,(R (R Z6880 u64 64) u68 68),Z2170,Z2170⟩,⟨(R u88 Z2881 88),(R (R Z7826 u44 44) u64 64),(R u88 Z2881 88),(R u88 Z2881 88)⟩,Z3848⟩,⟨⟨Z1356,(R Z6360 u28 28),Z1356,Z1356⟩,⟨(R u109 Z2322 109),(R Z7101 u71 71),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3042,(R (R Z5120 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z408 1),Z5373,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1583 93),(R Z6624 u104 104),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2587 49),Z7535,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3311⟩,⟨⟨(R Z931 u81 81),Z5759,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1847,(R Z6800 u68 68),Z1847,Z1847⟩,⟨Z2769,(R Z7725 u28 28),Z2769,Z2769⟩,Z3633⟩,⟨⟨(R u88 Z1178 88),(R Z6052 u70 70),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R Z2212 u44 44),(R Z6953 u70 70),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z2962,Z3881⟩,⟨⟨Z1396,(R Z6406 u28 28),Z1396,Z1396⟩,⟨(R u109 Z2360 109),(R (R Z7152 u44 44) u71 71),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3081,(R (R Z5142 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5172 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1468 29),(R (R Z6504 u28 28) u104 104),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u80 Z2468 80),(R Z7266 u104 104),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3102⟩,⟨⟨Z524,Z5401,Z524,Z524⟩,⟨(R u88 (R u80 Z1652 80) 88),Z6676,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨Z2645,(R Z7582 u28 28),Z2645,Z2645⟩,Z3359⟩,⟨⟨Z992,(R (R Z5822 u39 39) u103 103),Z992,Z992⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6839 u68 68),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2796,(R Z7778 u44 44),Z2796,Z2796⟩,Z3733⟩,⟨⟨(R u29 Z1255 29),(R Z6148 u71 71),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2274,(R (R (R Z7015 u64 64) u70 70) u104 104),Z2274,Z2274⟩,Z2995,(R (R Z5077 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5227 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1496 93),(R Z6544 u44 44),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2522,(R (R Z7370 u44 44) u104 104),Z2522,Z2522⟩,Z3206⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z5541,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R Z1761 u97 97),(R (R Z6717 u68 68) u70 70),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2671,Z7625,Z2671,Z2671⟩,Z3493⟩,⟨⟨Z1042,(R Z5974 u68 68),Z1042,Z1042⟩,⟨(R u109 Z2110 109),(R (R Z6860 u68 68) u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2843,(R Z7805 u104 104),Z2843,Z2843⟩,Z3799⟩,⟨⟨Z1342,(R Z6232 u64 64),Z1342,Z1342⟩,⟨(R u45 Z2304 45),(R Z7085 u71 71),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3026,(R (R Z5100 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5307,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 Z1554 29),Z6588,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2554 113),Z7497,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3294⟩,⟨⟨Z894,Z5691,Z894,Z894⟩,⟨Z1818,(R (R Z6744 u68 68) u71 71),Z1818,Z1818⟩,⟨Z2736,(R (R Z7712 u28 28) u44 44),Z2736,Z2736⟩,Z3575⟩,⟨⟨Z1128,(R Z6010 u68 68),Z1128,Z1128⟩,⟨Z2178,(R (R Z6892 u70 70) u71 71),Z2178,Z2178⟩,⟨(R u49 Z2895 49),(R (R Z7831 u44 44) u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3857⟩,⟨⟨Z1360,(R Z6372 u104 104),Z1360,Z1360⟩,⟨(R u109 Z2326 109),(R (R Z7122 u28 28) u71 71),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3046,(R (R Z5125 u14 14) u78 78)⟩⟩,⟨⟨⟨Z455,Z5379,Z455,Z455⟩,⟨(R u93 Z1593 93),(R Z6632 u44 44),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2591 49),(R Z7540 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3315⟩,⟨⟨Z936,(R (R Z5764 u39 39) u103 103),Z936,Z936⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z6807 u28 28) u68 68),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2774,(R Z7733 u104 104),Z2774,Z2774⟩,Z3642⟩,⟨⟨(R Z1200 u71 71),(R (R Z6072 u70 70) u104 104),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2220,(R Z6962 u70 70),Z2220,Z2220⟩,Z2975,Z3886⟩,⟨⟨Z1409,(R Z6420 u104 104),Z1409,Z1409⟩,⟨(R u45 Z2383 45),(R Z7161 u71 71),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3086,(R (R Z5147 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5161 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1441,Z6430,Z1441,Z1441⟩,⟨(R u45 Z2398 45),(R Z7207 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3091⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z5384,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R Z6648 u44 44),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2612 113),(R (R Z7545 u64 64) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3320⟩,⟨⟨(R Z960 u17 17),Z5787,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u109 Z1906 109),(R Z6813 u68 68),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2779,(R Z7748 u44 44),Z2779,Z2779⟩,Z3668⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),(R Z6084 u70 70),(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z2235,(R (R (R Z6984 u28 28) u70 70) u104 104),Z2235,Z2235⟩,Z2983,(R (R Z5061 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5179 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1485 93),(R Z6514 u28 28),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2482 u104 104),Z7278,(R Z2482 u104 104),(R Z2482 u104 104)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z556,Z5464,Z556,Z556⟩,⟨(R Z1736 u33 33),(R Z6688 u64 64),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨Z2650,Z7602,Z2650,Z2650⟩,Z3382⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z5848,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z2042,(R (R Z6847 u64 64) u68 68),Z2042,Z2042⟩,⟨Z2822,(R Z7786 u64 64),Z2822,Z2822⟩,Z3762⟩,⟨⟨(R u93 Z1299 93),Z6178,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2285,(R Z7023 u70 70),Z2285,Z2285⟩,Z3000,(R (R Z5082 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5246,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1502 29),Z6560,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2527 49),(R Z7377 u44 44),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5562 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R (R Z6724 u44 44) u68 68) u70 70),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2678,(R (R Z7696 u28 28) u64 64),Z2678,Z2678⟩,Z3503⟩,⟨⟨(R u93 Z1076 93),(R (R Z5988 u28 28) u68 68),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2128 109),(R (R (R Z6868 u44 44) u64 64) u68 68),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2868,(R Z7815 u104 104),Z2868,Z2868⟩,Z3818⟩,⟨⟨Z1348,Z6270,Z1348,Z1348⟩,⟨(R u109 Z2315 109),(R Z7091 u71 71),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3032,(R (R Z5111 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u14 14),Z5343,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u29 Z1565 29),(R (R Z6604 u44 44) u104 104),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2574,(R Z7516 u28 28),Z2574,Z2574⟩,Z3299⟩,⟨⟨(R Z908 u17 17),Z5716,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1825,(R Z6759 u68 68),Z1825,Z1825⟩,⟨Z2748,(R (R (R Z7717 u28 28) u44 44) u64 64),Z2748,Z2748⟩,Z3614⟩,⟨⟨(R Z1146 u70 70),(R Z6024 u68 68),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2184,(R Z6911 u70 70),Z2184,Z2184⟩,⟨(R u113 Z2934 113),Z7844,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3868⟩,⟨⟨(R Z1383 u28 28),Z6384,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2332 45),(R (R Z7138 u44 44) u71 71),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3051,(R (R Z5135 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z5165 u14 14) u39 39) u78 78) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1454,Z6444,Z1454,Z1454⟩,⟨(R u109 Z2421 109),(R (R Z7240 u28 28) u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3095⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z5389,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z6658,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2616 113),Z7552,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3333⟩,⟨⟨Z981,(R (R Z5794 u39 39) u103 103),Z981,Z981⟩,⟨Z1936,(R (R Z6830 u28 28) u68 68),Z1936,Z1936⟩,⟨Z2783,Z7761,Z2783,Z2783⟩,Z3694⟩,⟨⟨(R u88 Z1242 88),(R (R Z6100 u64 64) u70 70),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2239,(R (R (R Z6991 u28 28) u64 64) u70 70),Z2239,Z2239⟩,Z2987,(R (R Z5066 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5188 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1489 93),(R Z6524 u28 28),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2506 113),(R Z7312 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z560 u76 76),(R (R Z5473 u39 39) u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1752,(R Z6700 u64 64),Z1752,Z1752⟩,⟨Z2654,(R Z7609 u104 104),Z2654,Z2654⟩,Z3460⟩,⟨⟨(R u88 Z1022 88),Z5872,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z6851 u68 68),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2835,(R (R Z7798 u44 44) u104 104),Z2835,Z2835⟩,Z3767⟩,⟨⟨Z1316,(R Z6206 u44 44),Z1316,Z1316⟩,⟨(R Z2293 u76 76),(R Z7039 u71 71),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3006,(R (R Z5088 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5269 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1509 29),(R Z6572 u104 104),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2531 49),(R Z7387 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3259⟩,⟨⟨(R u80 Z757 80),Z5607,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1800,(R (R Z6735 u68 68) u71 71),Z1800,Z1800⟩,⟨(R u49 Z2682 49),(R (R Z7704 u28 28) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3528⟩,⟨⟨(R u93 Z1088 93),(R Z5996 u68 68),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z2157 u44 44),(R (R Z6873 u64 64) u68 68),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u88 Z2875 88),(R Z7823 u44 44),(R u88 Z2875 88),(R u88 Z2875 88)⟩,Z3830⟩,⟨⟨Z1353,Z6350,Z1353,Z1353⟩,⟨(R u109 Z2319 109),(R Z7098 u71 71),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3037,(R (R Z5116 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),Z5369,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u29 Z1569 29),(R Z6612 u104 104),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2578 49),(R Z7531 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3304⟩,⟨⟨Z927,(R (R Z5731 u39 39) u103 103),Z927,Z927⟩,⟨Z1834,(R Z6797 u68 68),Z1834,Z1834⟩,⟨Z2757,(R Z7721 u28 28),Z2757,Z2757⟩,Z3618⟩,⟨⟨(R Z1170 u24 24),(R Z6034 u70 70),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2188,(R Z6949 u70 70),Z2188,Z2188⟩,⟨Z2947,Z7849,Z2947,Z2947⟩,Z3878⟩,⟨⟨Z1392,Z6396,Z1392,Z1392⟩,⟨(R u109 Z2356 109),(R (R Z7146 u71 71) u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R Z5139 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R (R Z5169 u14 14) u39 39) u78 78) u103 103),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1463 u76 76),(R Z6496 u28 28),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7247 u28 28) u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3099⟩,⟨⟨(R u12 Z518 12),(R (R Z5395 u39 39) u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u88 (R u80 Z1649 80) 88),(R Z6670 u64 64),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨Z2640,(R Z7563 u64 64),Z2640,Z2640⟩,Z3352⟩,⟨⟨(R Z986 u81 81),Z5814,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1956,(R (R Z6834 u28 28) u68 68),Z1956,Z1956⟩,⟨Z2787,(R Z7771 u104 104),Z2787,Z2787⟩,Z3716⟩,⟨⟨(R u88 (R u72 Z1247 72) 88),(R (R Z6128 u28 28) u71 71),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨Z2270,(R Z7005 u70 70),Z2270,Z2270⟩,Z2991,(R (R Z5071 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5223,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1493 93),Z6536,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2512 113),(R Z7349 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3195⟩,⟨⟨Z564,(R (R Z5513 u39 39) u103 103),Z564,Z564⟩,⟨Z1757,(R Z6712 u64 64),Z1757,Z1757⟩,⟨Z2665,Z7618,Z2665,Z2665⟩,Z3488⟩,⟨⟨Z1030,(R (R Z5956 u68 68) u70 70),Z1030,Z1030⟩,⟨Z2083,(R (R (R Z6856 u44 44) u68 68) u104 104),Z2083,Z2083⟩,⟨(R Z2839 u103 103),(R (R (R Z7802 u44 44) u64 64) u104 104),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3794⟩,⟨⟨Z1336,Z6216,Z1336,Z1336⟩,⟨(R u45 Z2300 45),(R Z7064 u71 71),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3015,(R (R (R (R Z5094 u14 14) u39 39) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z5291 u39 39) u103 103),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 Z1533 93),Z6580,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2551 113),(R Z7493 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3291⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5680 u39 39) u103 103),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R (R Z6740 u68 68) u71 71) u104 104),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2720 113),(R (R Z7708 u28 28) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3566⟩,⟨⟨(R Z1117 u24 24),(R (R Z6004 u44 44) u68 68),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2171,(R Z6881 u68 68),Z2171,Z2171⟩,⟨(R u88 Z2884 88),(R Z7827 u44 44),(R u88 Z2884 88),(R u88 Z2884 88)⟩,Z3854⟩,⟨⟨Z1357,Z6366,Z1357,Z1357⟩,⟨(R u109 Z2323 109),(R Z7103 u71 71),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3043,(R (R Z5122 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z5374 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1590 93),(R (R Z6626 u64 64) u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2588 49),Z7536,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3312⟩,⟨⟨(R Z932 u81 81),Z5760,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1852,(R Z6801 u68 68),Z1852,Z1852⟩,⟨Z2770,(R (R Z7729 u28 28) u64 64),Z2770,Z2770⟩,Z3635⟩,⟨⟨(R u88 Z1179 88),(R (R Z6058 u28 28) u70 70),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2217,(R Z6954 u70 70),Z2217,Z2217⟩,Z2965,Z3882⟩,⟨⟨Z1406,(R Z6408 u28 28),Z1406,Z1406⟩,⟨(R u109 Z2361 109),(R (R Z7154 u44 44) u71 71),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3082,(R (R Z5144 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5173 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1473 29),(R (R Z6506 u28 28) u44 44),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u80 Z2471 80),(R (R Z7271 u64 64) u104 104),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3103⟩,⟨⟨Z550,Z5412,Z550,Z550⟩,⟨Z1712,Z6680,Z1712,Z1712⟩,⟨Z2646,(R (R Z7587 u28 28) u64 64),Z2646,Z2646⟩,Z3372⟩,⟨⟨Z993,(R (R Z5824 u39 39) u103 103),Z993,Z993⟩,⟨(R (R Z1973 u70 70) u104 104),(R (R Z6840 u68 68) u104 104),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2802,(R (R Z7781 u44 44) u64 64),Z2802,Z2802⟩,Z3756⟩,⟨⟨(R u93 Z1281 93),(R Z6150 u71 71),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2276,(R (R Z7016 u44 44) u70 70),Z2276,Z2276⟩,Z2996,(R (R Z5078 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5231,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1497 93),Z6548,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2523 49),(R Z7371 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3207⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R Z5543 u39 39) u103 103),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R Z1762 u97 97),(R (R Z6718 u68 68) u70 70),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2674,Z7628,Z2674,Z2674⟩,Z3495⟩,⟨⟨(R u29 Z1044 29),(R Z5976 u68 68),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2115 109),(R (R (R Z6862 u64 64) u68 68) u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2846,(R Z7806 u104 104),Z2846,Z2846⟩,Z3800⟩,⟨⟨Z1344,Z6238,Z1344,Z1344⟩,⟨(R u45 Z2305 45),(R Z7086 u71 71),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3028,(R (R Z5103 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z5310,(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R u29 Z1555 29),Z6592,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2555 113),(R Z7500 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3295⟩,⟨⟨(R Z904 u17 17),Z5692,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1819,(R (R (R Z6747 u64 64) u68 68) u71 71),Z1819,Z1819⟩,⟨Z2737,(R (R Z7713 u28 28) u44 44),Z2737,Z2737⟩,Z3589⟩,⟨⟨(R u88 Z1132 88),(R Z6012 u68 68),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2179,(R (R (R Z6893 u70 70) u71 71) u104 104),Z2179,Z2179⟩,⟨(R u113 Z2921 113),(R (R Z7832 u44 44) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3860⟩,⟨⟨Z1375,(R Z6374 u44 44),Z1375,Z1375⟩,⟨(R u109 Z2328 109),(R (R (R Z7127 u28 28) u64 64) u71 71),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3047,(R (R Z5126 u14 14) u78 78)⟩⟩,⟨⟨⟨Z459,Z5380,Z459,Z459⟩,⟨(R u93 Z1594 93),(R Z6634 u44 44),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2602 113),(R Z7541 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3316⟩,⟨⟨Z941,(R (R Z5765 u39 39) u103 103),Z941,Z941⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z6809 u68 68),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2775,Z7735,Z2775,Z2775⟩,Z3644⟩,⟨⟨(R u88 Z1228 88),(R (R Z6074 u44 44) u70 70),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2223,(R (R Z6963 u70 70) u104 104),Z2223,Z2223⟩,Z2976,(R (R Z5057 u14 14) u78 78)⟩,⟨⟨Z1410,(R Z6422 u44 44),Z1410,Z1410⟩,⟨(R u45 Z2385 45),(R (R Z7162 u64 64) u71 71),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3087,(R (R (R (R Z5149 u14 14) u39 39) u78 78) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5162 u14 14) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1443,Z6432,Z1443,Z1443⟩,⟨(R u109 Z2409 109),(R Z7214 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3092⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z5386,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R Z6652 u44 44) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2613 113),(R Z7546 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3321⟩,⟨⟨(R Z962 u17 17),Z5788,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u109 Z1917 109),(R Z6814 u68 68),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2780,(R Z7750 u44 44),Z2780,Z2780⟩,Z3689⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),(R Z6088 u70 70),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z2236,(R (R (R Z6985 u28 28) u44 44) u70 70),Z2236,Z2236⟩,Z2984,(R (R Z5062 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5180 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1486 93),(R Z6516 u28 28),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),(R Z7282 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z557,(R (R Z5465 u39 39) u103 103),Z557,Z557⟩,⟨Z1749,Z6692,Z1749,Z1749⟩,⟨Z2651,(R (R Z7605 u44 44) u104 104),Z2651,Z2651⟩,Z3384⟩,⟨⟨(R u88 Z1016 88),Z5850,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2044,(R (R Z6848 u68 68) u104 104),Z2044,Z2044⟩,⟨Z2828,Z7789,Z2828,Z2828⟩,Z3763⟩,⟨⟨(R Z1304 u81 81),(R Z6192 u28 28),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2290 u76 76),(R (R Z7026 u64 64) u70 70),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3002,(R (R Z5084 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5250 u39 39) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1504 29),Z6564,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2528 49),(R Z7379 u44 44),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3242⟩,⟨⟨Z724,(R (R Z5563 u39 39) u103 103),Z724,Z724⟩,⟨(R Z1789 u33 33),(R (R Z6725 u68 68) u70 70),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2679,(R (R Z7697 u28 28) u104 104),Z2679,Z2679⟩,Z3505⟩,⟨⟨(R u93 Z1077 93),(R Z5990 u68 68),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2133 u97 97),(R Z6869 u68 68),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u88 Z2870 88),(R Z7818 u44 44),(R u88 Z2870 88),(R u88 Z2870 88)⟩,Z3823⟩,⟨⟨Z1349,Z6274,Z1349,Z1349⟩,⟨(R u109 Z2316 109),(R Z7092 u71 71),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3033,(R (R Z5112 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z273 u8 8) u14 14),Z5352,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u29 Z1566 29),(R Z6606 u104 104),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2575,(R (R Z7521 u28 28) u64 64),Z2575,Z2575⟩,Z3301⟩,⟨⟨Z920,(R (R Z5717 u39 39) u103 103),Z920,Z920⟩,⟨Z1828,(R Z6776 u68 68),Z1828,Z1828⟩,⟨Z2749,(R Z7718 u28 28),Z2749,Z2749⟩,Z3615⟩,⟨⟨Z1148,(R (R Z6026 u64 64) u68 68),Z1148,Z1148⟩,⟨Z2185,(R (R Z6924 u70 70) u104 104),Z2185,Z2185⟩,⟨(R u113 Z2939 113),(R Z7845 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3874⟩,⟨⟨Z1388,Z6386,Z1388,Z1388⟩,⟨(R u45 Z2334 45),(R Z7139 u71 71),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3052,(R (R Z5136 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z5166 u14 14) u39 39) u78 78) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1457,(R Z6446 u64 64),Z1457,Z1457⟩,⟨(R u109 Z2424 109),(R (R Z7241 u28 28) u44 44),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3096⟩,⟨⟨Z512,(R (R Z5391 u39 39) u103 103),Z512,Z512⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z6660,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2617 113),Z7553,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3339⟩,⟨⟨(R Z983 u81 81),(R (R Z5795 u39 39) u103 103),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1937,(R (R (R Z6831 u28 28) u68 68) u104 104),Z1937,Z1937⟩,⟨Z2784,(R Z7762 u64 64),Z2784,Z2784⟩,Z3708⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),(R Z6114 u71 71),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z2240,(R (R Z7000 u64 64) u70 70),Z2240,Z2240⟩,Z2988,(R (R Z5067 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5190 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1490 93),(R Z6528 u28 28),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2507 113),(R (R Z7345 u28 28) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3158⟩,⟨⟨(R Z561 u76 76),Z5474,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1753,(R Z6706 u64 64),Z1753,Z1753⟩,⟨Z2659,(R Z7612 u44 44),Z2659,Z2659⟩,Z3462⟩,⟨⟨Z1024,Z5938,Z1024,Z1024⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z6852 u68 68),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R Z2836 u103 103),(R (R Z7799 u44 44) u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3773⟩,⟨⟨Z1327,Z6210,Z1327,Z1327⟩,⟨(R Z2294 u76 76),(R Z7040 u71 71),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3009,(R (R Z5090 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z5284,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u93 Z1527 93),(R Z6574 u44 44),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2532 49),Z7390,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3260⟩,⟨⟨(R Z776 u71 71),(R (R Z5628 u39 39) u103 103),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1801,(R (R (R Z6737 u28 28) u68 68) u71 71),Z1801,Z1801⟩,⟨(R u113 Z2708 113),(R (R (R Z7705 u28 28) u44 44) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3536⟩,⟨⟨(R Z1091 u81 81),(R (R Z5998 u68 68) u104 104),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z2159 u44 44),(R Z6876 u68 68),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2877,(R Z7824 u44 44),Z2877,Z2877⟩,Z3842⟩,⟨⟨Z1354,Z6352,Z1354,Z1354⟩,⟨(R u109 Z2320 109),(R (R Z7099 u71 71) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3038,(R (R Z5118 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),Z5370,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1580 93),(R Z6616 u104 104),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2579 49),(R Z7532 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3305⟩,⟨⟨Z929,(R (R Z5753 u39 39) u103 103),Z929,Z929⟩,⟨Z1837,(R (R Z6798 u68 68) u104 104),Z1837,Z1837⟩,⟨Z2762,(R (R Z7722 u28 28) u64 64),Z2762,Z2762⟩,Z3619⟩,⟨⟨(R Z1172 u24 24),(R Z6036 u70 70),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2189,(R Z6950 u70 70),Z2189,Z2189⟩,Z2958,Z3879⟩,⟨⟨Z1394,(R Z6398 u64 64),Z1394,Z1394⟩,⟨(R u109 Z2357 109),(R (R Z7150 u71 71) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R (R Z5140 u14 14) u39 39) u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z5170 u14 14) u39 39) u78 78) u103 103),Z35,Z35⟩,⟨(R Z1464 u76 76),(R Z6500 u28 28),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z7251,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3100⟩,⟨⟨(R u12 Z519 12),(R (R Z5396 u39 39) u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u88 Z1650 88),(R Z6672 u64 64),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2642,(R Z7579 u28 28),Z2642,Z2642⟩,Z3353⟩,⟨⟨(R Z988 u81 81),Z5815,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1967,(R (R Z6835 u28 28) u68 68),Z1967,Z1967⟩,⟨Z2791,(R (R Z7775 u64 64) u104 104),Z2791,Z2791⟩,Z3719⟩,⟨⟨(R u88 Z1249 88),(R Z6132 u71 71),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨Z2271,(R (R (R Z7009 u44 44) u70 70) u104 104),Z2271,Z2271⟩,Z2993,(R (R Z5072 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5224,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1494 93),(R Z6538 u104 104),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2515 113),(R (R Z7352 u28 28) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3199⟩,⟨⟨(R u12 Z567 12),Z5526,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1759 u97 97),(R (R (R Z6713 u68 68) u70 70) u71 71),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2668,Z7619,Z2668,Z2668⟩,Z3489⟩,⟨⟨(R u88 Z1033 88),(R (R Z5958 u68 68) u71 71),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u45 Z2084 45),(R (R Z6857 u68 68) u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2840,(R Z7803 u104 104),Z2840,Z2840⟩,Z3795⟩,⟨⟨Z1337,Z6224,Z1337,Z1337⟩,⟨(R u45 Z2301 45),(R Z7082 u71 71),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3018,(R (R Z5095 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5294,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1535 93),Z6582,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2552 113),(R Z7494 u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3292⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z5681 u39 39) u103 103),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R Z1815 u97 97),(R (R (R Z6741 u44 44) u68 68) u71 71),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2731,(R (R Z7709 u28 28) u104 104),Z2731,Z2731⟩,Z3570⟩,⟨⟨(R u88 Z1122 88),(R Z6006 u68 68),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2176,(R (R Z6887 u70 70) u71 71),Z2176,Z2176⟩,⟨(R Z2887 u104 104),(R Z7828 u44 44),(R Z2887 u104 104),(R Z2887 u104 104)⟩,Z3855⟩,⟨⟨Z1358,Z6368,Z1358,Z1358⟩,⟨(R u109 Z2324 109),(R Z7104 u71 71),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3044,(R (R Z5123 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z441 65),Z5375,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1591 93),(R (R Z6628 u64 64) u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2589 49),(R Z7538 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3313⟩,⟨⟨(R Z933 u81 81),(R (R Z5761 u39 39) u103 103),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1858,(R Z6802 u68 68),Z1858,Z1858⟩,⟨Z2771,(R (R Z7731 u28 28) u64 64),Z2771,Z2771⟩,Z3639⟩,⟨⟨(R u88 Z1181 88),(R (R Z6060 u28 28) u70 70),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2218,(R Z6955 u70 70),Z2218,Z2218⟩,Z2970,Z3883⟩,⟨⟨Z1407,Z6412,Z1407,Z1407⟩,⟨(R u109 Z2363 109),(R (R (R Z7157 u44 44) u64 64) u71 71),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3083,(R (R Z5145 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5174 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1477 29),(R (R Z6508 u28 28) u44 44),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u80 Z2474 80),(R Z7272 u44 44),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3104⟩,⟨⟨Z551,Z5413,Z551,Z551⟩,⟨Z1723,Z6682,Z1723,Z1723⟩,⟨Z2647,Z7594,Z2647,Z2647⟩,Z3373⟩,⟨⟨Z999,(R (R Z5827 u39 39) u103 103),Z999,Z999⟩,⟨(R (R Z1974 u70 70) u104 104),(R (R Z6841 u44 44) u68 68),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R Z2810 u39 39),Z7782,(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3758⟩,⟨⟨(R u93 Z1286 93),(R Z6156 u71 71),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2279,(R (R Z7017 u44 44) u70 70),Z2279,Z2279⟩,Z2997,(R (R Z5079 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5233,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1498 93),Z6550,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2524 49),(R Z7372 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3208⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5550,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1763 u97 97),(R (R (R Z6720 u28 28) u68 68) u70 70),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2675,Z7630,Z2675,Z2675⟩,Z3498⟩,⟨⟨(R u29 Z1051 29),(R Z5978 u68 68),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 Z2116 109),(R (R Z6863 u44 44) u68 68),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2852,(R (R Z7807 u64 64) u104 104),Z2852,Z2852⟩,Z3811⟩,⟨⟨Z1345,(R Z6252 u28 28),Z1345,Z1345⟩,⟨(R u45 Z2312 45),(R (R Z7087 u71 71) u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3029,(R (R Z5104 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),Z5313,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u29 Z1556 29),Z6596,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2556 113),(R Z7513 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3296⟩,⟨⟨(R Z905 u17 17),Z5705,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨Z1821,(R Z6754 u68 68),Z1821,Z1821⟩,⟨Z2738,(R (R Z7714 u28 28) u44 44),Z2738,Z2738⟩,Z3591⟩,⟨⟨(R u88 Z1134 88),(R Z6014 u68 68),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2180,(R (R (R Z6894 u44 44) u70 70) u71 71),Z2180,Z2180⟩,⟨(R u113 Z2927 113),Z7835,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3861⟩,⟨⟨Z1378,Z6378,Z1378,Z1378⟩,⟨Z2329,(R Z7128 u71 71),Z2329,Z2329⟩,Z3048,(R (R Z5127 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u12 Z475 12),Z5381,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1595 93),(R Z6636 u44 44),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2603 113),(R Z7542 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3317⟩,⟨⟨Z954,(R (R Z5766 u39 39) u103 103),Z954,Z954⟩,⟨(R (R Z1870 u68 68) u104 104),(R (R Z6810 u68 68) u104 104),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2776,(R (R Z7741 u44 44) u104 104),Z2776,Z2776⟩,Z3645⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),(R (R Z6076 u44 44) u70 70),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2224,(R (R Z6964 u44 44) u70 70),Z2224,Z2224⟩,Z2978,(R (R Z5058 u14 14) u78 78)⟩,⟨⟨Z1411,(R Z6424 u44 44),Z1411,Z1411⟩,⟨(R u45 Z2386 45),(R Z7165 u71 71),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3088,(R (R Z5154 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5163 u14 14) u78 78),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1446,Z6436,Z1446,Z1446⟩,⟨(R u109 Z2411 109),Z7217,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3093⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z5387,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z6654,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2614 113),(R Z7548 u44 44),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3326⟩,⟨⟨Z979,(R (R Z5792 u39 39) u103 103),Z979,Z979⟩,⟨Z1924,(R Z6815 u68 68),Z1924,Z1924⟩,⟨Z2781,(R (R Z7753 u44 44) u64 64),Z2781,Z2781⟩,Z3690⟩,⟨⟨(R u88 Z1240 88),(R Z6092 u70 70),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2237,(R (R Z6986 u28 28) u70 70),Z2237,Z2237⟩,Z2985,(R (R Z5064 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5181 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1487 93),(R Z6518 u28 28),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2492 49),Z7285,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z558,Z5471,Z558,Z558⟩,⟨Z1750,Z6696,Z1750,Z1750⟩,⟨Z2652,(R Z7606 u104 104),Z2652,Z2652⟩,Z3385⟩,⟨⟨Z1019,Z5851,Z1019,Z1019⟩,⟨Z2047,(R (R Z6849 u44 44) u68 68),Z2047,Z2047⟩,⟨Z2831,(R Z7793 u64 64),Z2831,Z2831⟩,Z3764⟩,⟨⟨Z1307,(R Z6202 u104 104),Z1307,Z1307⟩,⟨(R Z2291 u76 76),(R Z7029 u70 70),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3003,(R (R Z5085 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5251,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1505 29),(R Z6566 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2529 49),(R (R Z7382 u44 44) u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3246⟩,⟨⟨(R Z747 u16 16),(R (R Z5564 u39 39) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R (R Z6730 u64 64) u68 68) u70 70),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2680,(R Z7699 u28 28),Z2680,Z2680⟩,Z3506⟩,⟨⟨(R u93 Z1082 93),(R Z5992 u68 68),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2136,(R Z6870 u68 68),Z2136,Z2136⟩,⟨Z2871,(R Z7819 u44 44),Z2871,Z2871⟩,Z3825⟩,⟨⟨Z1350,Z6276,Z1350,Z1350⟩,⟨(R u109 Z2317 109),(R (R Z7094 u64 64) u71 71),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3034,(R (R Z5113 u14 14) u78 78)⟩⟩,⟨⟨⟨Z314,Z5353,Z314,Z314⟩,⟨(R u29 Z1567 29),(R Z6608 u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2576 49),(R Z7523 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3302⟩,⟨⟨Z924,(R (R Z5728 u39 39) u103 103),Z924,Z924⟩,⟨Z1830,(R Z6793 u68 68),Z1830,Z1830⟩,⟨Z2750,(R Z7719 u28 28),Z2750,Z2750⟩,Z3616⟩,⟨⟨Z1161,(R (R Z6028 u64 64) u68 68),Z1161,Z1161⟩,⟨Z2186,(R Z6926 u70 70),Z2186,Z2186⟩,⟨Z2942,Z7846,Z2942,Z2942⟩,Z3875⟩,⟨⟨Z1389,Z6388,Z1389,Z1389⟩,⟨(R u45 Z2335 45),(R (R Z7144 u64 64) u71 71),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3054,(R (R Z5137 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5167 u14 14) u39 39) u78 78) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1460 u76 76),(R Z6448 u64 64),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2435,(R Z7244 u28 28),Z2435,Z2435⟩,Z3097⟩,⟨⟨(R u12 Z513 12),(R (R Z5393 u39 39) u103 103),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u88 Z1637 88),Z6664,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2628,(R Z7556 u64 64),Z2628,Z2628⟩,Z3341⟩,⟨⟨(R Z984 u81 81),Z5800,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1940,(R (R (R Z6832 u28 28) u44 44) u68 68),Z1940,Z1940⟩,⟨Z2785,(R (R Z7769 u44 44) u104 104),Z2785,Z2785⟩,Z3710⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),(R Z6120 u71 71),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z2241,(R (R Z7001 u70 70) u104 104),Z2241,Z2241⟩,Z2989,(R (R Z5069 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),(R (R Z5191 u14 14) u78 78),(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨(R u93 Z1491 93),(R (R Z6530 u28 28) u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2508 113),(R (R Z7346 u28 28) u44 44),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z562 u76 76),Z5478,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1755,(R Z6708 u64 64),Z1755,Z1755⟩,⟨Z2660,(R Z7614 u44 44),Z2660,Z2660⟩,Z3463⟩,⟨⟨(R u88 Z1026 88),Z5942,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z6853 u68 68),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R Z2837 u103 103),(R (R Z7800 u44 44) u104 104),(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z3774⟩,⟨⟨(R Z1330 u28 28),Z6212,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2297 45),(R (R Z7060 u71 71) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3011,(R (R Z5091 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u12 Z149 12),(R (R Z5286 u39 39) u103 103),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u93 Z1530 93),(R Z6576 u44 44),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2549 113),(R Z7490 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3261⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5670,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z6738 u68 68) u71 71),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2713 113),(R (R Z7706 u28 28) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3540⟩,⟨⟨Z1095,(R (R Z6000 u68 68) u104 104),Z1095,Z1095⟩,⟨Z2164,(R (R Z6877 u64 64) u68 68),Z2164,Z2164⟩,⟨(R u88 Z2879 88),(R Z7825 u44 44),(R u88 Z2879 88),(R u88 Z2879 88)⟩,Z3847⟩,⟨⟨Z1355,(R Z6358 u28 28),Z1355,Z1355⟩,⟨(R u109 Z2321 109),(R (R Z7100 u44 44) u71 71),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3041,(R (R (R (R Z5119 u14 14) u39 39) u78 78) u103 103)⟩⟩,⟨⟨⟨(R (R Z325 u8 8) u39 39),Z5372,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1581 93),(R Z6620 u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2586 49),Z7533,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3307⟩,⟨⟨(R Z930 u81 81),Z5757,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1846,(R (R Z6799 u44 44) u68 68),Z1846,Z1846⟩,⟨Z2768,(R Z7723 u28 28),Z2768,Z2768⟩,Z3632⟩,⟨⟨(R u88 Z1175 88),(R Z6046 u70 70),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2209,(R (R Z6951 u70 70) u104 104),Z2209,Z2209⟩,Z2959,Z3880⟩,⟨⟨Z1395,(R Z6400 u64 64),Z1395,Z1395⟩,⟨(R u109 Z2358 109),(R (R (R Z7151 u64 64) u71 71) u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3080,(R (R Z5141 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z5171 u14 14) u39 39) u78 78) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1465 u76 76),(R (R Z6502 u28 28) u104 104),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z7265 u44 44) u104 104),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3101⟩,⟨⟨(R u12 Z522 12),Z5399,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u80 Z1651 80),Z6674,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2644,(R (R Z7581 u28 28) u44 44),Z2644,Z2644⟩,Z3357⟩,⟨⟨Z989,(R (R Z5820 u39 39) u103 103),Z989,Z989⟩,⟨(R Z1971 u104 104),(R (R (R Z6838 u28 28) u64 64) u68 68),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2792,(R Z7776 u44 44),Z2792,Z2792⟩,Z3722⟩,⟨⟨Z1254,(R Z6146 u71 71),Z1254,Z1254⟩,⟨Z2273,(R (R Z7010 u70 70) u104 104),Z2273,Z2273⟩,Z2994,(R (R Z5075 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5226,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1495 93),(R Z6540 u104 104),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7356,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3205⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R Z5534 u39 39) u103 103),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R Z1760 u97 97),(R (R Z6714 u68 68) u70 70),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2669,(R Z7622 u64 64),Z2669,Z2669⟩,Z3491⟩,⟨⟨(R Z1039 u68 68),(R (R Z5960 u68 68) u71 71),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u45 Z2095 45),(R (R Z6859 u68 68) u104 104),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2841,(R Z7804 u104 104),Z2841,Z2841⟩,Z3797⟩,⟨⟨Z1341,Z6228,Z1341,Z1341⟩,⟨(R u45 Z2302 45),(R (R Z7084 u28 28) u71 71),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3023,(R (R Z5098 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5296,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1553,Z6584,Z1553,Z1553⟩,⟨(R u113 Z2553 113),Z7496,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3293⟩,⟨⟨Z883,(R (R Z5683 u39 39) u103 103),Z883,Z883⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z6742 u68 68) u71 71),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2734,(R (R (R Z7711 u28 28) u64 64) u104 104),Z2734,Z2734⟩,Z3572⟩,⟨⟨(R u88 Z1125 88),(R Z6008 u68 68),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2177,(R (R Z6888 u70 70) u71 71),Z2177,Z2177⟩,⟨Z2893,(R (R Z7829 u44 44) u64 64),Z2893,Z2893⟩,Z3856⟩,⟨⟨Z1359,(R Z6370 u104 104),Z1359,Z1359⟩,⟨(R u109 Z2325 109),(R Z7105 u71 71),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3045,(R (R Z5124 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z447 65),Z5376,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1592 93),(R Z6630 u44 44),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2590 49),(R (R Z7539 u44 44) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3314⟩,⟨⟨(R Z934 u81 81),(R (R Z5762 u39 39) u103 103),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z6805 u64 64) u68 68),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2772,(R (R Z7732 u28 28) u64 64),Z2772,Z2772⟩,Z3641⟩,⟨⟨Z1187,(R Z6064 u70 70),Z1187,Z1187⟩,⟨Z2219,(R (R Z6958 u64 64) u70 70),Z2219,Z2219⟩,Z2973,Z3885⟩,⟨⟨Z1408,Z6416,Z1408,Z1408⟩,⟨Z2382,(R Z7159 u71 71),Z2382,Z2382⟩,Z3085,(R (R Z5146 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5175 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1483 29),(R Z6510 u28 28),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u80 Z2477 80),(R Z7274 u44 44),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3105⟩,⟨⟨Z554,Z5415,Z554,Z554⟩,⟨(R Z1734 u33 33),Z6684,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2648,(R Z7597 u104 104),Z2648,Z2648⟩,Z3375⟩,⟨⟨Z1005,(R (R Z5832 u39 39) u103 103),Z1005,Z1005⟩,⟨(R Z1975 u70 70),(R Z6842 u68 68),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2815,Z7783,Z2815,Z2815⟩,Z3759⟩,⟨⟨(R u93 Z1287 93),(R (R Z6166 u64 64) u71 71),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2280,(R (R Z7018 u44 44) u70 70),Z2280,Z2280⟩,Z2998,(R (R (R (R Z5080 u14 14) u39 39) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5234,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1499 93),Z6552,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2525 49),(R Z7374 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3209⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5551 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1765,(R (R Z6722 u68 68) u70 70),Z1765,Z1765⟩,⟨Z2676,(R (R Z7689 u28 28) u104 104),Z2676,Z2676⟩,Z3500⟩,⟨⟨(R u29 Z1057 29),(R Z5980 u68 68),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z2121 109),(R (R Z6864 u44 44) u68 68),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7810 u104 104),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3813⟩,⟨⟨Z1346,(R Z6262 u104 104),Z1346,Z1346⟩,⟨(R u109 Z2313 109),(R (R Z7088 u44 44) u71 71),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3030,(R (R (R (R Z5107 u14 14) u39 39) u78 78) u103 103)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),Z5324,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u29 Z1557 29),(R Z6600 u64 64),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2557 113),(R (R Z7514 u28 28) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3297⟩,⟨⟨(R Z906 u17 17),Z5707,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1822,(R (R Z6757 u44 44) u68 68),Z1822,Z1822⟩,⟨Z2743,(R (R Z7715 u28 28) u44 44),Z2743,Z2743⟩,Z3594⟩,⟨⟨(R u88 Z1136 88),(R Z6016 u68 68),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2182,(R (R Z6895 u70 70) u71 71),Z2182,Z2182⟩,⟨(R u113 Z2928 113),Z7838,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3864⟩,⟨⟨Z1380,Z6380,Z1380,Z1380⟩,⟨(R u45 Z2330 45),(R (R Z7129 u71 71) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3049,(R (R Z5128 u14 14) u78 78)⟩⟩,⟨⟨⟨Z495,(R (R Z5382 u39 39) u103 103),Z495,Z495⟩,⟨Z1604,(R Z6638 u44 44),Z1604,Z1604⟩,⟨(R u113 Z2604 113),(R Z7543 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3318⟩,⟨⟨(R Z957 u17 17),(R (R Z5767 u39 39) u103 103),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R Z1894 u33 33) u39 39),(R (R Z6811 u44 44) u68 68),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨Z2777,(R Z7742 u104 104),Z2777,Z2777⟩,Z3649⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),(R Z6080 u70 70),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z2225,(R Z6965 u70 70),Z2225,Z2225⟩,Z2979,(R (R Z5059 u14 14) u78 78)⟩,⟨⟨Z1412,Z6426,Z1412,Z1412⟩,⟨(R u45 Z2394 45),(R Z7168 u71 71),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3089,(R (R (R (R Z5157 u14 14) u39 39) u78 78) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22789 ok22789)
