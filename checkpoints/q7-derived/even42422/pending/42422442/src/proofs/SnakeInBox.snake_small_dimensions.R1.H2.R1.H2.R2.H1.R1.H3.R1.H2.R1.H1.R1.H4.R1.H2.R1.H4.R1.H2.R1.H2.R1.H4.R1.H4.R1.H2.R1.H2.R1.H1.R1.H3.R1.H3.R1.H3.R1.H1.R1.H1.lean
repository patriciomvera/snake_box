import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s33654 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 57349) (lf 57349)) (node (lf 11745419399) (lf 116561118134336) (lf 11745419399) (lf 11745419399)) (node (lf 106115624304816) (lf 1071953478740197424) (lf 106115624304816) (lf 106115624304816)) (node (lf 1925351) (lf 7674674279463350894614) (lf 1925351) (lf 1925351))) (node (node (lf 9740205143287027277828) (lf 3440993) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 61026184060967) (lf 9371846803936382615596) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262142083443769540) (lf 96766150443016) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726091) (lf 118761215164496) (lf 15906726091) (lf 15906726091))) (node (node (lf 97316511015053) (lf 6641602564839673528336) (lf 97316511015053) (lf 97316511015053)) (node (lf 1089971177462849682) (lf 139652204838996) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 121510599237829) (lf 6493929530858903093260) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507057660081) (lf 7969876246530466807864) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 13745439023113) (lf 7822230218754297856024) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622745) (lf 828747553519894548) (lf 12416622745) (lf 12416622745)) (node (lf 14564368537) (lf 130851414065166) (lf 14564368537) (lf 14564368537)) (lf 135256306548920))) (node (node (node (lf 1409392645) (lf 3178801) (lf 1409392645) (lf 1409392645)) (node (lf 15637733513) (lf 131955623329876) (lf 15637733513) (lf 15637733513)) (node (lf 1468229558448218118) (lf 1107993270875504708) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 15638241477) (lf 135250937036836) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624254603) (lf 3375473) (lf 13624254603) (lf 13624254603)) (node (lf 8781442908838841073806) (lf 9371810776238875213870) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12249124497688330010636) (lf 792708309798223880) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 15906676909) (lf 15838740588) (lf 15906676909) (lf 15906676909))) (node (node (lf 10134659219) (lf 9371756716550672252944) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 747682759421771784) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 6125057699778824273932) (lf 48934106488855) (lf 48934106488855)) (node (lf 64329148440629) (lf 8781541999571487998020) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 101715094462601) (lf 9371909843336049639448) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564851) (lf 972862741730230294) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 90169885884436) (lf 1827027) (lf 1827027)) (lf 115457138711704186097745982))) (node (node (node (lf 7231862348606289805445) (lf 3375425) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1044936280432214152) (lf 100066161770526) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57730333745223) (lf 118757658722392) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798631) (lf 114361021104176) (lf 7986798631) (lf 7986798631))) (node (node (lf 25840603766799) (lf 3473791) (lf 25840603766799) (lf 25840603766799)) (node (lf 11216124835161333678096) (lf 131953475846196) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132505178546321) (lf 8560181037701221892104) (lf 132505178546321) (lf 132505178546321)) (node (lf 9372026984762366017710) (lf 7231952435987167510576) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 954862087250813074) (lf 131951059927056) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101717107859607) (lf 747682759690207244) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 7231952416195958210572) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443416757) (lf 1071964472044535876) (lf 16443416757) (lf 16443416757))) (node (node (lf 1269899) (lf 105564659515436) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 16509747227) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 8560117993903508357140) (lf 6510338079) (lf 6510338079)) (lf 3285391))) (node (node (node (lf 10134610055) (lf 3391821) (lf 10134610055) (lf 10134610055)) (node (lf 90671650296583557193433100) (lf 6641611587432091074604) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 110514274869385) (lf 78074452492296) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960349040712) (lf 114362363281476) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 783713206245908614) (lf 98965710602256) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 132504104607917) (lf 8855337980866691924032) (lf 132504104607917) (lf 132504104607917)) (node (lf 16309182611) (lf 8781713103371979554824) (lf 16309182611) (lf 16309182611)) (node (lf 62129722695761) (lf 8560226095687728234544) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118207768879251) (lf 139648178307096) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953542169) (lf 747682759824424974) (lf 35737953542169) (lf 35737953542169)) (node (lf 48933972287513) (lf 8781713105571002810380) (lf 48933972287513) (lf 48933972287513)) (node (lf 140204310421719) (lf 8560262142076933308496) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1315106070263537668) (lf 100067638165556) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 12819292319) (lf 792724804284579878) (lf 12819292319) (lf 12819292319)) (node (lf 12987084341976450662480) (lf 1044916486001197076) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 3522833)))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 1106053) (lf 1106053)) (node (lf 100617059360903) (lf 1638472) (lf 100617059360903) (lf 100617059360903)) (node (lf 5704851525) (lf 882806692436803640) (lf 5704851525) (lf 5704851525)) (node (lf 1876069) (lf 7674737329858134196246) (lf 1876069) (lf 1876069))) (node (node (lf 84122371432581) (lf 3539297) (lf 84122371432581) (lf 84122371432581)) (node (lf 34637770711055) (lf 8855392013067104190508) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560262142083443753096) (lf 114358336749576) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15772246187) (lf 135253889826896) (lf 15772246187) (lf 15772246187))) (node (node (lf 114910844559503) (lf 8855211853688846254096) (lf 114910844559503) (lf 114910844559503)) (node (lf 64324987412517) (lf 8855401042256591503444) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771093) (lf 91268860657676) (lf 134704738771093) (lf 134704738771093)) (node (lf 8892402629997261095088) (lf 7674737348549831868472) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 48929945346057) (lf 7379517368183718068248) (lf 48929945346057) (lf 48929945346057)) (node (lf 1581241) (lf 972862741596012564) (lf 1581241) (lf 1581241)) (node (lf 8265118743802991411352) (lf 9076734911060837531662) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 1040507))) (node (node (node (lf 4630683653) (lf 3408183) (lf 4630683653) (lf 4630683653)) (node (lf 12416491657) (lf 139654083887216) (lf 12416491657) (lf 12416491657)) (node (lf 117661167575174) (lf 1044943975603830854) (lf 117661167575174) (lf 117661167575174)) (node (lf 16443547845) (lf 107763280150566) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 3195253) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 117659421818926) (lf 1450033) (lf 1450033)) (node (lf 6510223433) (lf 8560117987306438590472) (lf 6510223433) (lf 6510223433)) (node (lf 69826572574767) (lf 16375611508) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7748434236364146507923) (lf 9371765723749927010320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 936833943771676680) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103366625961301253300994070) (lf 6494001588452941152268) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2007283) (lf 9076734940747651481668) (lf 2007283) (lf 2007283))) (node (node (lf 119309428007061) (lf 98966650126366) (lf 119309428007061) (lf 119309428007061)) (node (lf 1466523) (lf 85222218530838) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 107762072190996) (lf 1728667) (lf 1728667)) (lf 140204243140798))) (node (node (node (lf 2617319431) (lf 3522881) (lf 2617319431) (lf 2617319431)) (node (lf 11745468587) (lf 7896071241543333707806) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874309) (lf 1108016360619688046) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 130853695766576) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961448974183116652550) (lf 83572547584016) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318524526737) (lf 7379562420672666271798) (lf 97318524526737) (lf 97318524526737)) (node (lf 131955422724240) (lf 7969930263337716285448) (lf 131955422724240) (lf 131955422724240)) (node (lf 1144045712696983726) (lf 7674728336952530599984) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1237015) (lf 9372026932528314974224) (lf 1237015) (lf 1237015)) (node (lf 135802505322647) (lf 891797947766325260) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061571222) (lf 8560172032700990390284) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975162455) (lf 936857582734803014) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10551960982613777399822) (lf 117659287601196) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523358271) (lf 1269888) (lf 8523358271) (lf 8523358271)) (node (lf 15101321431) (lf 8560172037099036901396) (lf 15101321431) (lf 15101321431)) (lf 3482023))) (node (node (node (lf 13355901063) (lf 3391829) (lf 13355901063) (lf 13355901063)) (node (lf 97318390243469) (lf 6715425585324827770924) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668906183) (lf 6493920521460625080328) (lf 128107668906183) (lf 128107668906183)) (node (lf 16175145191) (lf 130855037943876) (lf 16175145191) (lf 16175145191))) (node (node (lf 26939175854093) (lf 1179664) (lf 26939175854093) (lf 26939175854093)) (node (lf 16174686353) (lf 139650862661696) (lf 16174686353) (lf 16174686353)) (node (lf 48933972254741) (lf 7969633027961332547596) (lf 48933972254741) (lf 48933972254741)) (node (lf 70926084153425) (lf 8707836077074692112432) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 100615582834823) (lf 86871619387416) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719541) (lf 891797947900542990) (lf 106115288719541) (lf 106115288719541)) (node (lf 12691792317210304249880) (lf 82472901722126) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16577896681) (lf 1044949471350030416) (lf 16577896681) (lf 16577896681))) (node (node (lf 12148056197) (lf 116560312827956) (lf 12148056197) (lf 12148056197)) (node (lf 17114325151) (lf 936839992360697894) (lf 17114325151) (lf 17114325151)) (node (lf 1013431976714764496) (lf 107762206408726) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3277079)))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1204359) (lf 1204359)) (node (lf 12416508069) (lf 139651399532616) (lf 12416508069) (lf 12416508069)) (node (lf 125908377215173) (lf 1071957876786708536) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258149) (lf 972859991474765846) (lf 7047258149) (lf 7047258149))) (node (node (lf 10268844169) (lf 3211625) (lf 10268844169) (lf 10268844169)) (node (lf 97318524510375) (lf 98967723868206) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436432453) (lf 135249057988616) (lf 5436432453) (lf 5436432453)) (node (lf 7584194605) (lf 135254426697816) (lf 7584194605) (lf 7584194605))) (node (node (lf 114910844559497) (lf 95667175669776) (lf 114910844559497) (lf 114910844559497)) (node (lf 64325255864341) (lf 96767426125872) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406084) (lf 108861046964236) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986913395) (lf 7969930289725995352120) (lf 7986913395) (lf 7986913395))) (node (node (lf 48932092846101) (lf 8855301930079440338968) (lf 48932092846101) (lf 48932092846101)) (node (lf 516147) (lf 81372451397652) (lf 516147) (lf 516147)) (node (lf 778315) (lf 6051207677487115059220) (lf 778315) (lf 778315)) (lf 16376365244))) (node (node (node (lf 11074084997) (lf 3178809) (lf 11074084997) (lf 11074084997)) (node (lf 15637881009) (lf 7084333437505344225310) (lf 15637881009) (lf 15637881009)) (node (lf 1646665) (lf 108862054072390) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 127554489745446) (lf 7449944167) (lf 7449944167))) (node (node (lf 79174300680324) (lf 3449251) (lf 79174300680324) (lf 79174300680324)) (node (lf 35737416622097) (lf 100067638165556) (lf 35737416622097) (lf 35737416622097)) (node (lf 6510223377) (lf 7969876220142187741192) (lf 6510223377) (lf 6510223377)) (node (lf 140203907735787) (lf 8560181053094384680996) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 83418980840614172431630340) (lf 9371810759746200797200) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424633258007) (lf 1098963530357309448) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804250415315) (lf 8707610877302113878028) (lf 135804250415315) (lf 135804250415315)) (node (lf 2007269) (lf 8781623064364780814404) (lf 2007269) (lf 2007269))) (node (node (lf 972878684850667668) (lf 1294366) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362575917) (lf 12349300792) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 127553281785876) (lf 6510321749) (lf 6510321749)) (lf 70927023743041))) (node (node (node (lf 4764852231) (lf 3293509) (lf 4764852231) (lf 4764852231)) (node (lf 15772016811) (lf 116558836432926) (lf 15772016811) (lf 15772016811)) (node (lf 57729259970569) (lf 5460866824533992112136) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 107764488110136) (lf 16040911015) (lf 16040911015))) (node (node (lf 96216999387271) (lf 7379382255796850196496) (lf 96216999387271) (lf 96216999387271)) (node (lf 16174686383) (lf 109963377180726) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 8560262102494514708488) (lf 1728595) (lf 1728595)) (node (lf 62129856946225) (lf 8781532981377116962864) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 47832447000599) (lf 98966247473176) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 1071941932861472780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 7969885229540465754124) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880279) (lf 972886379753832518) (lf 16577880279) (lf 16577880279))) (node (node (lf 999886538786652302) (lf 100067235512366) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228243487) (lf 882795697320525860) (lf 4228243487) (lf 4228243487)) (node (lf 14967038111) (lf 7674737328758622568468) (lf 14967038111) (lf 14967038111)) (lf 3227913))) (node (node (node (lf 13745036271623) (lf 3211609) (lf 13745036271623) (lf 13745036271623)) (node (lf 130303739076749) (lf 9371756731943835041836) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035269) (lf 8559955857719852957704) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241481) (lf 114362497499206) (lf 15638241481) (lf 15638241481))) (node (node (lf 44533509398543) (lf 6346391609265000529936) (lf 44533509398543) (lf 44533509398543)) (node (lf 3557187603) (lf 9371909865326282195008) (lf 3557187603) (lf 3557187603)) (node (lf 102762089264516544363790356) (lf 6789068428839538032652) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 111225898279995991998988336) (lf 8781695110963702595632) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 118209782210711) (lf 6420241640352802766872) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526455) (lf 1071941932995690510) (lf 12953526455) (lf 12953526455)) (node (lf 15101272279) (lf 96766553096206) (lf 15101272279) (lf 15101272279)) (node (lf 16577798329) (lf 1062968267906056280) (lf 16577798329) (lf 16577798329))) (node (node (lf 125906229502117) (lf 105565330604086) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228421268288241712) (lf 1098969578946330662) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 123709958062288) (lf 127553416003606) (lf 123709958062288) (lf 123709958062288)) (lf 3359007)))) (node (node (node (node (lf 872488965) (lf 3457325) (lf 872488965) (lf 872488965)) (node (lf 11879637129) (lf 1966192) (lf 11879637129) (lf 11879637129)) (node (lf 1026937276696404100) (lf 972885282054144068) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7852564517) (lf 108862657576996) (lf 7852564517) (lf 7852564517))) (node (node (lf 7379382255801213173892) (lf 3342697) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 131404458746023) (lf 8855256906177794457646) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436383245) (lf 7674638242969750470664) (lf 5436383245) (lf 5436383245)) (node (lf 15906726061) (lf 134155988795496) (lf 15906726061) (lf 15906726061))) (node (node (lf 936845489248256140) (lf 6715425569931664982032) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 101716973625493) (lf 698139315229851656) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 129751768203276) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880275) (lf 7674737355146901635140) (lf 16577880275) (lf 16577880275))) (node (node (lf 10330573028832560988168) (lf 123155503644696) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564861) (lf 792718756635082774) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 7231799298206673846292) (lf 1827037) (lf 1827037)) (lf 70927023792239))) (node (node (node (lf 13221601413) (lf 3391803) (lf 13221601413) (lf 13221601413)) (node (lf 1044936280432230564) (lf 98966650126366) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 40136939708425) (lf 1107999867945271376) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986864231) (lf 11141120038) (lf 7986864231) (lf 7986864231))) (node (node (lf 94567664820356) (lf 3359103) (lf 94567664820356) (lf 94567664820356)) (node (lf 62126769446957) (lf 8855337974269622157364) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192721) (lf 9002893888271801679880) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735727) (lf 7674737338654227218470) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117108257235077) (lf 8855337954478412857360) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104703966975552176150) (lf 698139315498287116) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441649815) (lf 7674638245168773726220) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443547829) (lf 9076843027138708570180) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269787) (lf 139648580960286) (lf 1269787) (lf 1269787)) (node (lf 1581245) (lf 14496784472) (lf 1581245) (lf 1581245)) (node (lf 1810645) (lf 9933160468) (lf 1810645) (lf 1810645)) (lf 3162371))) (node (node (node (lf 9597689991) (lf 3227975) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416805) (lf 8855392005370522796062) (lf 59926672416805) (lf 59926672416805)) (node (lf 57730333745161) (lf 8781280757807751200776) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870068535266164902) (lf 127555697705016) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6420178585566483398790) (lf 9371630615761105649680) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12953460909) (lf 139650191573046) (lf 12953460909) (lf 12953460909)) (node (lf 16309199059) (lf 8707908112678497615880) (lf 16309199059) (lf 16309199059)) (node (lf 70926084202577) (lf 8560181059691454447664) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 84022336846697872777953286) (lf 1245208) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1515577) (lf 698139315632504846) (lf 1515577) (lf 1515577)) (node (lf 53332287348761) (lf 936825696897597452) (lf 53332287348761) (lf 53332287348761)) (node (lf 17114783927) (lf 1044943973791891526) (lf 17114783927) (lf 17114783927))) (node (node (lf 1351717) (lf 116559910174766) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 1071946881670430756) (lf 12953575599) (lf 12953575599)) (node (lf 106390194929471084095537232) (lf 936830094944108564) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3162383))) (node (node (node (lf 79791760533807327459983364) (lf 3539291) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8707709976289488486540) (lf 8855301941074556616748) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595131529) (lf 7231799291609604079624) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145161) (lf 130855172161606) (lf 16175145161) (lf 16175145161))) (node (node (lf 44533509398537) (lf 7379409277394614468624) (lf 44533509398537) (lf 44533509398537)) (node (lf 16308936883) (lf 9371909869724328706120) (lf 16308936883) (lf 16308936883)) (node (lf 119311307530437) (lf 7969660049559096819724) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192074449) (lf 1062946277673500720) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7896026202252887867526) (lf 95667712540696) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 10403086356) (lf 12416639129) (lf 12416639129)) (node (lf 14564384921) (lf 114358739402766) (lf 14564384921) (lf 14564384921)) (node (lf 16443449529) (lf 1071984263253835880) (lf 16443449529) (lf 16443449529))) (node (node (lf 1324087980348203014) (lf 117659958689846) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 11806492703664571351088) (lf 891809493645049904) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1594336947366314084) (lf 7674638250666331865110) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3490079))))) (node (node (node (node (node (lf 90117) (lf 3260709) (lf 90117) (lf 90117)) (node (lf 15503581351) (lf 117660629778496) (lf 15503581351) (lf 15503581351)) (node (lf 106115624272048) (lf 1098975076504469552) (lf 106115624272048) (lf 106115624272048)) (node (lf 1990887) (lf 7305793441184017317910) (lf 1990887) (lf 1990887))) (node (node (lf 9731907719) (lf 3473761) (lf 9731907719) (lf 9731907719)) (node (lf 61026184060943) (lf 117659287601196) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560226109437932765320) (lf 101164197019656) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 127557308317776) (lf 15906726059) (lf 15906726059))) (node (node (lf 114908697059469) (lf 7084324422609508073488) (lf 114908697059469) (lf 114908697059469)) (node (lf 1482805) (lf 131955757547606) (lf 1482805) (lf 1482805)) (node (lf 134705007239381) (lf 7231799293808627335180) (lf 134705007239381) (lf 134705007239381)) (node (lf 132506789224625) (lf 8560172056890246201400) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 31337759301653) (lf 7896017195049270280216) (lf 31337759301653) (lf 31337759301653)) (node (lf 1515701) (lf 882790749048438804) (lf 1515701) (lf 1515701)) (node (lf 15101272265) (lf 135249460641806) (lf 15101272265) (lf 15101272265)) (lf 1108019664322756792))) (node (node (node (lf 2483134469) (lf 3211569) (lf 2483134469) (lf 2483134469)) (node (lf 12416589989) (lf 139652204838996) (lf 12416589989) (lf 12416589989)) (node (lf 12027736550504451858438) (lf 107762542444612) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16443613413) (lf 11006902308) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476787339) (lf 3457393) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 109962840309806) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12249124504285802479628) (lf 7231952413996934955016) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1080994218402152620) (lf 135255903092846) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14161191059) (lf 7084369458605781860368) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 828747552714588168) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254295) (lf 7305649320498383061004) (lf 65426915254295) (lf 65426915254295)) (node (lf 1675403390463148084) (lf 9076689904751377694788) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 119307280507017) (lf 9372026936926361485336) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564843) (lf 1044920335768289302) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 91269397528596) (lf 1827019) (lf 1827019)) (lf 115457101795695841518534718))) (node (node (node (lf 1105927) (lf 3440961) (lf 1105927) (lf 1105927)) (node (lf 3154485291) (lf 8855256897381701435422) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964745) (lf 1071984265065775208) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 118759067680816) (lf 6912794663) (lf 6912794663))) (node (node (lf 25840603750411) (lf 3506559) (lf 25840603750411) (lf 25840603750411)) (node (lf 11216124835161333661712) (lf 139650057355316) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 132506252353681) (lf 8707754990291166740488) (lf 132506252353681) (lf 132506252353681)) (node (lf 1080995317913796782) (lf 7305739412282139934768) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7822230218758660702340) (lf 139647641436176) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802102669479) (lf 792718755963994124) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 7305739392490930634764) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 7969930297422576746566) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 109962706092076) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 16510050422) (lf 4362592311) (lf 4362592311)) (node (lf 8523604055) (lf 7305793440084505690132) (lf 8523604055) (lf 8523604055)) (lf 3293443))) (node (node (node (lf 11208351879) (lf 3457357) (lf 11208351879) (lf 11208351879)) (node (lf 90673421238059478307651620) (lf 95669054717996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119311039013063) (lf 5534689829625983565832) (lf 119311039013063) (lf 119311039013063)) (node (lf 1621353597059760200) (lf 118760409858116) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 783713206178758790) (lf 100065222246416) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 132503030833297) (lf 116561118134336) (lf 132503030833297) (lf 132503030833297)) (node (lf 1089988771796639890) (lf 78074720927756) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 62129722695729) (lf 8781587024572645507120) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 87421443301511) (lf 6346391613663047041048) (lf 87421443301511) (lf 87421443301511)) (node (lf 1405154423445291032) (lf 792718756098211854) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 53332287234073) (lf 1062926486464200716) (lf 53332287234073) (lf 53332287234073)) (node (lf 140204310323415) (lf 972891877311971408) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12148121765) (lf 105565196386356) (lf 12148121765) (lf 12148121765)) (node (lf 17114325175) (lf 828753601303609382) (lf 17114325175) (lf 17114325175)) (node (lf 12987084341976316444752) (lf 91269531746326) (lf 12987084341976316444752) (lf 12987084341976316444752)) (lf 3195157)))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 116561655005256) (lf 127005875364007) (lf 127005875364007)) (node (lf 6778691653) (lf 891813891691561016) (lf 6778691653) (lf 6778691653)) (node (lf 7315726437) (lf 8560181045397803286550) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731907717) (lf 3162467) (lf 9731907717) (lf 9731907717)) (node (lf 61026049777679) (lf 9371900847131911159852) (lf 61026049777679) (lf 61026049777679)) (node (lf 876619) (lf 118756383326216) (lf 876619) (lf 876619)) (node (lf 1071986469458493610) (lf 13959692368) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 97316510998665) (lf 6641611572038928285712) (lf 97316510998665) (lf 97316510998665)) (node (lf 33538930286629) (lf 9371909876321398472788) (lf 33538930286629) (lf 33538930286629)) (node (lf 134705007206597) (lf 96766418878476) (lf 134705007206597) (lf 134705007206597)) (node (lf 1085498367919390896) (lf 7969885253729721565240) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 48932092846103) (lf 7822239225953552613400) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953526425) (lf 1044920335634071572) (lf 12953526425) (lf 12953526425)) (node (lf 778333) (lf 8707836058382994440206) (lf 778333) (lf 778333)) (lf 1007731))) (node (node (node (lf 4630814725) (lf 3424567) (lf 4630814725) (lf 4630814725)) (node (lf 15637880997) (lf 6420241643651337650206) (lf 15637880997) (lf 15637880997)) (node (lf 126457260597382) (lf 1071965573368102982) (lf 126457260597382) (lf 126457260597382)) (node (lf 16443547813) (lf 108862791794726) (lf 16443547813) (lf 16443547813))) (node (node (lf 3020038157) (lf 3277173) (lf 3020038157) (lf 3020038157)) (node (lf 35737416622125) (lf 131953073193006) (lf 35737416622125) (lf 35737416622125)) (node (lf 7583965257) (lf 828737106817253384) (lf 7583965257) (lf 7583965257)) (node (lf 69826438324271) (lf 16509829238) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1220629) (lf 7379562399781945344016) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 972862740790706184) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 7231871351402665394188) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662517) (lf 936856483223175236) (lf 16443662517) (lf 16443662517))) (node (node (lf 119309428007049) (lf 100066161770526) (lf 119309428007049) (lf 119309428007049)) (node (lf 1400987) (lf 11007123492) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 108861583835156) (lf 1663131) (lf 1663131)) (lf 140203706269886))) (node (node (node (lf 4764803079) (lf 3547567) (lf 4764803079) (lf 4764803079)) (node (lf 11611234443) (lf 109961766567966) (lf 11611234443) (lf 11611234443)) (node (lf 44535120437257) (lf 130852286627950) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 134152230699056) (lf 15638257831) (lf 15638257831))) (node (node (lf 87420906365067) (lf 6420151563962208682000) (lf 87420906365067) (lf 87420906365067)) (node (lf 132503030849709) (lf 105565330604086) (lf 132503030849709) (lf 132503030849709)) (node (lf 131956429430928) (lf 8560226073697495678984) (lf 131956429430928) (lf 131956429430928)) (node (lf 1974385) (lf 7969876242132420296752) (lf 1974385) (lf 1974385))) (node (node (lf 17044108140563) (lf 86871619387416) (lf 17044108140563) (lf 17044108140563)) (node (lf 135801968320663) (lf 936833944040112140) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 8707745985290935238668) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975031351) (lf 8560262136579375169606) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 105014031999119) (lf 131952938975276) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309039) (lf 747687708499165220) (lf 4228309039) (lf 4228309039)) (node (lf 17114603743) (lf 8781532965983954173972) (lf 17114603743) (lf 17114603743)) (lf 3547567))) (node (node (node (lf 13356032135) (lf 3359063) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577765) (lf 7084360466799689891884) (lf 130304007577765) (lf 130304007577765)) (node (lf 119310502125705) (lf 7231790284410349322248) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257865) (lf 134153572876356) (lf 15638257865) (lf 15638257865))) (node (node (lf 44531361898509) (lf 116557896908816) (lf 44531361898509) (lf 44531361898509)) (node (lf 132504104607889) (lf 8265096213702441074752) (lf 132504104607889) (lf 132504104607889)) (node (lf 64327403610133) (lf 8707502790911056789516) (lf 64327403610133) (lf 64327403610133)) (node (lf 70926084153393) (lf 8781623053369664536624) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 118209782161559) (lf 7822131139562495524888) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639157) (lf 936833944174329870) (lf 12416639157) (lf 12416639157)) (node (lf 123709622509781) (lf 7674521152677973508110) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577896665) (lf 8707908156658962727000) (lf 16577896665) (lf 16577896665))) (node (node (lf 15369412773) (lf 117659824472116) (lf 15369412773) (lf 15369412773)) (node (lf 1581121) (lf 972868789379727398) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764496) (lf 108861718052886) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3326231)))) (node (node (node (node (lf 1204363) (lf 3326247) (lf 1204363) (lf 1204363)) (node (lf 11208532105) (lf 1736788) (lf 11208532105) (lf 11208532105)) (node (lf 125358554284229) (lf 101165472677944) (lf 125358554284229) (lf 125358554284229)) (node (lf 7315693637) (lf 1044917585512824854) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187435657) (lf 3228009) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318524477583) (lf 8855247898978539700270) (lf 97318524477583) (lf 97318524477583)) (node (lf 7315480645) (lf 9127854088) (lf 7315480645) (lf 7315480645)) (node (lf 7315693613) (lf 14496563288) (lf 7315693613) (lf 7315693613))) (node (node (lf 792713258540826760) (lf 7822203192758487072784) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64325524299813) (lf 107762542403652) (lf 64325524299813) (lf 64325524299813)) (node (lf 8117540287063797563540) (lf 114358605185036) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 111830139851395719213236274) (lf 8560226100085774745656) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 48932092846089) (lf 9371810764144247308312) (lf 48932092846089) (lf 48932092846089)) (node (lf 516139) (lf 10403102742) (lf 516139) (lf 516139)) (node (lf 778267) (lf 6124994653782087483412) (lf 778267) (lf 778267)) (lf 15839494332))) (node (node (node (lf 13221568645) (lf 3211577) (lf 13221568645) (lf 13221568645)) (node (lf 15637815433) (lf 7379481342685233922078) (lf 15637815433) (lf 15637815433)) (node (lf 44535120453701) (lf 972891879123910736) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986815079) (lf 129753513033766) (lf 7986815079) (lf 7986815079))) (node (node (lf 774698310208405636) (lf 3187075) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62126769446959) (lf 8855256909476329340980) (lf 62126769446959) (lf 62126769446959)) (node (lf 7583965201) (lf 8560172030501967134728) (lf 7583965201) (lf 7583965201)) (node (lf 132507192090799) (lf 8707836070477622345764) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516071190675) (lf 109960827043856) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633159703) (lf 1107970729612066824) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748119) (lf 747674512547692556) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007253) (lf 9076770969544670511172) (lf 2007253) (lf 2007253))) (node (node (lf 7969822186296669536392) (lf 116558836432926) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4094074925) (lf 13154607172) (lf 4094074925) (lf 4094074925)) (node (lf 794717) (lf 130851816718356) (lf 794717) (lf 794717)) (lf 70927023611969))) (node (node (node (lf 2617434119) (lf 3342661) (lf 2617434119) (lf 2617434119)) (node (lf 1417261) (lf 117658348077086) (lf 1417261) (lf 1417261)) (node (lf 57730333810761) (lf 76974940848136) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781959) (lf 108863999754296) (lf 16577781959) (lf 16577781959))) (node (node (lf 96217938927759) (lf 83572547584016) (lf 96217938927759) (lf 96217938927759)) (node (lf 106114751783057) (lf 7896107283534492270646) (lf 106114751783057) (lf 106114751783057)) (node (lf 5839167571) (lf 8707836055084459556872) (lf 5839167571) (lf 5839167571)) (node (lf 70926084202601) (lf 882802292578353200) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 30238650327059) (lf 100065759117336) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076626847213796245654) (lf 1098963530625744908) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603593) (lf 8707754992490189996044) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577880247) (lf 8707908146763358076998) (lf 16577880247) (lf 16577880247))) (node (node (lf 999903581552459926) (lf 105564793733166) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341871) (lf 891802896575283236) (lf 8523341871) (lf 8523341871)) (node (lf 17114587295) (lf 7969885233938512265236) (lf 17114587295) (lf 17114587295)) (lf 3260681))) (node (node (node (lf 40133315338247) (lf 3277145) (lf 40133315338247) (lf 40133315338247)) (node (lf 6936768500368374268044) (lf 100067101294636) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455598217) (lf 9076464691784659927048) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908965) (lf 118760544075846) (lf 1908965) (lf 1908965))) (node (node (lf 26939175837705) (lf 6420178585559972954128) (lf 26939175837705) (lf 26939175837705)) (node (lf 7717953587) (lf 131954818023496) (lf 7717953587) (lf 7717953587)) (node (lf 102762974726248130400632852) (lf 7231790286609372577804) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 9076843016143592292400) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6715326495144419672198) (lf 8855211858086892765208) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953526455) (lf 1098963530759962638) (lf 12953526455) (lf 12953526455)) (node (lf 123709622509721) (lf 101164599672846) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577667257) (lf 1071975467160813656) (lf 16577667257) (lf 16577667257))) (node (node (lf 125905692565637) (lf 109963377180726) (lf 125905692565637) (lf 125905692565637)) (node (lf 11806492703664705601592) (lf 1107976778201088038) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 123709823844560) (lf 134150485868566) (lf 123709823844560) (lf 123709823844560)) (lf 3408159)))) (node (node (node (node (lf 1409359877) (lf 3522861) (lf 1409359877) (lf 1409359877)) (node (lf 15637815463) (lf 2080894) (lf 15637815463) (lf 15637815463)) (node (lf 125358554259588) (lf 1044942876092203076) (lf 125358554259588) (lf 125358554259588)) (node (lf 6778560549) (lf 114360215797796) (lf 6778560549) (lf 6778560549))) (node (node (lf 1138699) (lf 3162479) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 9371765740242601426990) (lf 131403384938639) (lf 131403384938639)) (node (lf 7315529741) (lf 7969786148149640167432) (lf 7315529741) (lf 7315529741)) (node (lf 16175177957) (lf 135255500439656) (lf 16175177957) (lf 16175177957))) (node (node (lf 936845489248256136) (lf 7084360451406527102992) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 134702591025301) (lf 698140414741495816) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834291348) (lf 130851279847436) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577880243) (lf 7969885260326791331908) (lf 16577880243) (lf 16577880243))) (node (node (lf 84122774184073) (lf 131951596797976) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548467) (lf 882790749182656534) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 7305586274501646270484) (lf 1810643) (lf 1810643)) (lf 115457138711704186634747998))) (node (node (node (lf 11074183301) (lf 3473723) (lf 11074183301) (lf 11074183301)) (node (lf 1044931881714614408) (lf 8855247890182446678046) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 48933703852103) (lf 1044953871208480856) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927751) (lf 101166881374256) (lf 7449927751) (lf 7449927751))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 62125695672337) (lf 116560312827956) (lf 62125695672337) (lf 62125695672337)) (node (lf 12396716473473078722576) (lf 882780302345797640) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 140203773485231) (lf 8707836071577133973542) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117110136316053) (lf 116557896908816) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407757334) (lf 698140415009931276) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164807) (lf 7969786150348663422988) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443416757) (lf 1044942874280263748) (lf 16443416757) (lf 16443416757))) (node (node (lf 253979) (lf 95669054717996) (lf 253979) (lf 253979)) (node (lf 12685058221) (lf 15570526312) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 7674638249566820237332) (lf 1826911) (lf 1826911)) (lf 3187075))) (node (node (node (lf 10134560903) (lf 3260743) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416781) (lf 9371900839435329765406) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455614661) (lf 9002641686692668473352) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 129754720993336) (lf 1908841) (lf 1908841))) (node (node (lf 711647915559436422) (lf 86871082516496) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11879686289) (lf 8855401025763917086774) (lf 11879686289) (lf 11879686289)) (node (lf 14295916691) (lf 8781695088973470040072) (lf 14295916691) (lf 14295916691)) (node (lf 70926084202545) (lf 8707755012281399296048) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 84023517546404981246148614) (lf 116558433779736) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953558581) (lf 698140415144149006) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106505241) (lf 8560262104693537964044) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577781975) (lf 8781713137456840015942) (lf 16577781975) (lf 16577781975))) (node (node (lf 1315079681447600132) (lf 117659421818926) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 12953575583) (lf 1098968479434702884) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738600517712) (lf 8560262109091584475156) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244303))) (node (node (node (lf 9740205138888510980100) (lf 3318163) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709976289488437388) (lf 9371810775139363586092) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107668971721) (lf 7305586267904576503816) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908937) (lf 134153707094086) (lf 1908937) (lf 1908937))) (node (node (lf 10035389090457605750796) (lf 8855148803294062952464) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12282388627) (lf 9372026963314640552008) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771155) (lf 8559955859918876213260) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507191877809) (lf 1071953476928258096) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7896026205551489900678) (lf 8855220865286147522584) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953526453) (lf 738675560972320788) (lf 12953526453) (lf 12953526453)) (node (lf 15101272277) (lf 118756785979406) (lf 15101272277) (lf 15101272277)) (node (lf 15638143161) (lf 1071986462277091436) (lf 15638143161) (lf 15638143161))) (node (node (lf 1324114368627269638) (lf 139650191573046) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 869299194305118384) (lf 936845489918836784) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892581) (lf 7969786155846221561878) (lf 1892581) (lf 1892581)) (lf 3522847))))) (node (node (node (node (node (lf 155655) (lf 3309861) (lf 155655) (lf 155655)) (node (lf 15503646887) (lf 131954281152576) (lf 15503646887) (lf 15503646887)) (node (lf 106115490054320) (lf 1107982275759226928) (lf 106115490054320) (lf 106115490054320)) (node (lf 1990891) (lf 7674728322658879438870) (lf 1990891) (lf 1990891))) (node (node (lf 10268778631) (lf 3490145) (lf 10268778631) (lf 10268778631)) (node (lf 25841409253391) (lf 131952938975276) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262138234951729288) (lf 107761266884616) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943819) (lf 129756331606096) (lf 16040943819) (lf 16040943819))) (node (node (lf 97316511015049) (lf 7379472327789397770256) (lf 97316511015049) (lf 97316511015049)) (node (lf 31339638579237) (lf 139652339056726) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704738771141) (lf 675616918509633548) (lf 134704738771141) (lf 134704738771141)) (node (lf 1085498367919587536) (lf 9076680890955053170744) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 48929945346069) (lf 9371756720948718764056) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416622745) (lf 891797948303196180) (lf 12416622745) (lf 12416622745)) (node (lf 15101272217) (lf 9530507278) (lf 15101272217) (lf 15101272217)) (lf 135255501242552))) (node (node (node (lf 4630618117) (lf 3244337) (lf 4630618117) (lf 4630618117)) (node (lf 11879620745) (lf 131955757547606) (lf 11879620745) (lf 11879620745)) (node (lf 1468229559387742214) (lf 936857584546742342) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 15906676933) (lf 96768163708966) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624270987) (lf 3482023) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 8855337970971087274030) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12249124504285802430476) (lf 7305739390291907379208) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1957999) (lf 15972958318) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 100065222246416) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 882790748243132424) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426781003799) (lf 7674584201973245181964) (lf 65426781003799) (lf 65426781003799)) (node (lf 13724904574675183108148) (lf 891820486949388356) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 101715094446217) (lf 94568603549726) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564827) (lf 1071941933532561430) (lf 1564827) (lf 1564827)) (node (lf 1826971) (lf 96766955749396) (lf 1826971) (lf 1826971)) (lf 140204243271902))) (node (node (node (lf 1006706695) (lf 3473729) (lf 1006706695) (lf 1006706695)) (node (lf 3020251147) (lf 9371765731446508404766) (lf 3020251147) (lf 3020251147)) (node (lf 57729259986953) (lf 1099005862830047336) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 127555160834096) (lf 16040927463) (lf 16040927463))) (node (node (lf 25840603750407) (lf 3539327) (lf 25840603750407) (lf 25840603750407)) (node (lf 11879702701) (lf 8855392017465150701620) (lf 11879702701) (lf 11879702701)) (node (lf 131956429430984) (lf 8781541966586139164680) (lf 131956429430984) (lf 131956429430984)) (node (lf 1144046262788374702) (lf 8560118009296671146032) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 954862087049461892) (lf 8855391997673941401616) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802102669463) (lf 828747552983023628) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571270) (lf 7305793435686459179020) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975260759) (lf 8560226107782356140102) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10551960965571011592206) (lf 1409068) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592303) (lf 16509788278) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 7674728321559367811092) (lf 6376054815) (lf 6376054815)) (lf 3350935))) (node (node (node (lf 13355835527) (lf 3539277) (lf 13355835527) (lf 13355835527)) (node (lf 90673421238059478307651596) (lf 8855220876281263800364) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107132035271) (lf 81372987424776) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621357445551800392) (lf 127556503011396) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 1187857) (lf 105562780467216) (lf 1187857) (lf 1187857)) (node (lf 12953460881) (lf 117660629778496) (lf 12953460881) (lf 12953460881)) (node (lf 1744981) (lf 7231763265011608305676) (lf 1744981) (lf 1744981)) (node (lf 70926084186193) (lf 936845488106897456) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 100615985504407) (lf 6641539518842936737816) (lf 100615985504407) (lf 100615985504407)) (node (lf 1405158271937331224) (lf 828747553117241358) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 12691760790363645214744) (lf 5534689832924518449166) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 140204310192311) (lf 9003056057440805912656) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11611185285) (lf 109963242962996) (lf 11611185285) (lf 11611185285)) (node (lf 12819226783) (lf 882796796832153638) (lf 12819226783) (lf 12819226783)) (node (lf 123710025179345) (lf 96767089967126) (lf 123710025179345) (lf 123710025179345)) (lf 3277077)))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 1204357) (lf 1204357)) (node (lf 1035927981531652230) (lf 117661166649416) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5704818693) (lf 936849887965347896) (lf 5704818693) (lf 5704818693)) (node (lf 7852597349) (lf 8560226081394077073430) (lf 7852597349) (lf 7852597349))) (node (node (lf 10268778629) (lf 3309923) (lf 10268778629) (lf 10268778629)) (node (lf 91276186993368266130636814) (lf 8855401020266358947884) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 614411) (lf 127552476479496) (lf 614411) (lf 614411)) (node (lf 1941613) (lf 127557845188696) (lf 1941613) (lf 1941613))) (node (node (lf 114908697043081) (lf 7084333429808762830864) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638464533) (lf 9372026969911710318676) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330671253) (lf 101164465455116) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367650955440) (lf 8560181064089500958776) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 31337759285257) (lf 105563317338136) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515673) (lf 1071941933398343700) (lf 1515673) (lf 1515673)) (node (lf 761939) (lf 8781713106670514438158) (lf 761939) (lf 761939)) (lf 16376496348))) (node (node (node (lf 9463472261) (lf 3506487) (lf 9463472261) (lf 9463472261)) (node (lf 15637717129) (lf 7084324430306089467934) (lf 15637717129) (lf 15637717129)) (node (lf 1035945575462789254) (lf 1098987171132375110) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15369543845) (lf 114360350015526) (lf 15369543845) (lf 15369543845))) (node (node (lf 95117487743115) (lf 3252619) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189365777) (lf 139649654702126) (lf 26941189365777) (lf 26941189365777)) (node (lf 5436416017) (lf 7305793433487435923464) (lf 5436416017) (lf 5436416017)) (node (lf 110621361578709332567834670) (lf 7305793448880598712356) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 46732801155093) (lf 105562780467216) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772698647) (lf 1044920334828765192) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215052822) (lf 7305658327697637818380) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443662549) (lf 8560262135479863541828) (lf 16443662549) (lf 16443662549))) (node (node (lf 828746454143238280) (lf 105563719991326) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 855787295240175770) (lf 11141341222) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 999920077649821850) (lf 114359142055956) (lf 999920077649821850) (lf 999920077649821850)) (lf 1148553160883421374))) (node (node (node (lf 1543626759) (lf 3178821) (lf 1543626759) (lf 1543626759)) (node (lf 15772000427) (lf 7896107270340352737310) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745221) (lf 134150821511284) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 135251742343216) (lf 16577847527) (lf 16577847527))) (node (node (lf 96216999387275) (lf 6641512492847125954576) (lf 96216999387275) (lf 96216999387275)) (node (lf 12953460911) (lf 7822284278442500816950) (lf 12953460911) (lf 12953460911)) (node (lf 1080987069898621072) (lf 9002947931467330224136) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 62129856946281) (lf 8560172052492199690288) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 30238650343447) (lf 94568200896536) (lf 30238650343447) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 972862741059141644) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 882782501369053196) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13798700558169410289718) (lf 8707836089169320017990) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 122606218043535) (lf 139649520484396) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228309023) (lf 792723704772952100) (lf 4228309023) (lf 4228309023)) (node (lf 15101321375) (lf 9076680871163843870740) (lf 15101321375) (lf 15101321375)) (lf 3178761))) (node (node (node (lf 7305658333200028598407) (lf 3424599) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304007577741) (lf 98967589650476) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595147913) (lf 7305577260705321746440) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908967) (lf 135253084520516) (lf 1908967) (lf 1908967))) (node (node (lf 26939175854089) (lf 131951059927056) (lf 26939175854089) (lf 26939175854089)) (node (lf 8855301943827497320592) (lf 8855392024062220468288) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 64327135043605) (lf 5534689831825006821388) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129454063665) (lf 972874285125926960) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 100615985488019) (lf 8855148807692109463576) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107974297) (lf 972862741193359374) (lf 101717107974297) (lf 101717107974297)) (node (lf 14564384981) (lf 90169483231246) (lf 14564384981) (lf 14564384981)) (node (lf 16577896633) (lf 8781695132953935151192) (lf 16577896633) (lf 16577896633))) (node (node (lf 15369281669) (lf 131953475846196) (lf 15369281669) (lf 15369281669)) (node (lf 70922862534705) (lf 1044926383417786406) (lf 70922862534705) (lf 70922862534705)) (node (lf 123709958095064) (lf 114359276273686) (lf 123709958095064) (lf 123709958095064)) (lf 3424537)))) (node (node (node (node (lf 80273610948740) (lf 3375405) (lf 80273610948740) (lf 80273610948740)) (node (lf 15637733541) (lf 1753174) (lf 15637733541) (lf 15637733541)) (node (lf 116561655931012) (lf 891820488761327684) (lf 116561655931012) (lf 116561655931012)) (node (lf 7315693605) (lf 91270471270436) (lf 7315693605) (lf 7315693605))) (node (node (lf 13490069641) (lf 3260777) (lf 13490069641) (lf 13490069641)) (node (lf 131403519221927) (lf 7084369475098456277038) (lf 131403519221927) (lf 131403519221927)) (node (lf 5033730061) (lf 7231916385199915925512) (lf 5033730061) (lf 5033730061)) (node (lf 16175177963) (lf 129757942218856) (lf 16175177963) (lf 16175177963))) (node (node (lf 936828446616682632) (lf 7895990169053459496976) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64324987297813) (lf 698134917183275016) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406036) (lf 118756651761676) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896691) (lf 8781695115361749106744) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330573011789929414664) (lf 9371846792941266337816) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 417835) (lf 738675561106538518) (lf 417835) (lf 417835)) (node (lf 680011) (lf 6493929535256949604372) (lf 680011) (lf 680011)) (lf 134156258083004))) (node (node (node (lf 10000375941) (lf 3277113) (lf 10000375941) (lf 10000375941)) (node (lf 15637880969) (lf 95668115193886) (lf 15637880969) (lf 15637880969)) (node (lf 48933166964805) (lf 1044949473161969744) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274567) (lf 130853024677926) (lf 7047274567) (lf 7047274567))) (node (node (lf 94567664820362) (lf 3219847) (lf 94567664820362) (lf 94567664820362)) (node (lf 62125695688721) (lf 105565196386356) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192777) (lf 8707745983091911983112) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735783) (lf 8781713118765142343716) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117108257235091) (lf 7822320286348798918672) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407855654) (lf 85221279006728) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110881991) (lf 7231916387398939181068) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007221) (lf 972885280242204740) (lf 2007221) (lf 2007221))) (node (node (lf 972878684850667656) (lf 117658348077086) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953559221) (lf 13288824902) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 134150351650836) (lf 15101305045) (lf 15101305045)) (lf 70926084087873))) (node (node (node (lf 4764917767) (lf 3162439) (lf 4764917767) (lf 4764917767)) (node (lf 59926403964965) (lf 131951999451166) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933703852041) (lf 6789032397843495747592) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 114361557975096) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938911371) (lf 7822104113566684741648) (lf 96217938911371) (lf 96217938911371)) (node (lf 132504104607919) (lf 9371846809433940754486) (lf 132504104607919) (lf 132504104607919)) (node (lf 7718215763) (lf 8781623031379431981064) (lf 7718215763) (lf 7718215763)) (node (lf 62129856913489) (lf 7674737344151785357360) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 47830836371475) (lf 105563317338136) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651826838) (lf 1107970729880502284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603545) (lf 891789700623810572) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783975) (lf 8781695123058330501190) (lf 17114783975) (lf 17114783975))) (node (node (lf 999903581552459918) (lf 109962840309806) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523341855) (lf 972867689868099620) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 8560181044298291658772) (lf 1843297) (lf 1843297)) (lf 3293449))) (node (node (node (lf 40133852274697) (lf 3359067) (lf 40133852274697) (lf 40133852274697)) (node (lf 8707709976289488486564) (lf 7379562415175108132908) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107668906181) (lf 82472499068936) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175145161) (lf 127556637229126) (lf 16175145161) (lf 16175145161))) (node (node (lf 44531361882121) (lf 6715326490739862650896) (lf 44531361882121) (lf 44531361882121)) (node (lf 12282405043) (lf 139651399532616) (lf 12282405043) (lf 12282405043)) (node (lf 102762974708232082422267924) (lf 7305577262904345001996) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192107217) (lf 1044931879163985968) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7895918115861830975622) (lf 6715398552731947221016) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416639129) (lf 1107970730014720014) (lf 12416639129) (lf 12416639129)) (node (lf 14564384969) (lf 107761669537806) (lf 14564384969) (lf 14564384969)) (node (lf 16443580633) (lf 8781713156148537688168) (lf 16443580633) (lf 16443580633))) (node (node (lf 1026919682631049348) (lf 1490998) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11806492703664705601584) (lf 91269868027942) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 843877) (lf 135249997512726) (lf 843877) (lf 843877)) (lf 3440927)))) (node (node (node (node (lf 2483101701) (lf 3359023) (lf 2483101701) (lf 2483101701)) (node (lf 12416508041) (lf 117661971955796) (lf 12416508041) (lf 12416508041)) (node (lf 1630279) (lf 1071964473856475204) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 129753378816036) (lf 15906709733) (lf 15906709733))) (node (node (lf 1006739467) (lf 3285391) (lf 1006739467) (lf 1006739467)) (node (lf 7010555477762724118670) (lf 105564793733166) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7315431437) (lf 8560081958509419560968) (lf 7315431437) (lf 7315431437)) (node (lf 132507057823917) (lf 15570305128) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 936845489248239752) (lf 98965710602256) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 103915996881045) (lf 10402988040) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 135249326424076) (lf 1761367) (lf 1761367)) (node (lf 1108019665060905138) (lf 8560181070686570725444) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 101715094462613) (lf 139648178307096) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548459) (lf 891797948437413910) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 7674521155976508391444) (lf 1810635) (lf 1810635)) (lf 115457138711704186634747966))) (node (node (node (lf 13221666949) (lf 3522875) (lf 13221666949) (lf 13221666949)) (node (lf 1044936279761125512) (lf 7084369466302363254814) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729796874311) (lf 1071975468972752984) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 107763951239216) (lf 7449927719) (lf 7449927719))) (node (node (lf 17043571204107) (lf 3408255) (lf 17043571204107) (lf 17043571204107)) (node (lf 62126769446929) (lf 117659824472116) (lf 62126769446929) (lf 62126769446929)) (node (lf 132506252353737) (lf 7674737322161552801800) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773452463) (lf 972868787567788070) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 810731505810817156) (lf 117657408552976) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730988573316399126) (lf 10403020812) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116164759) (lf 8560081960708442816524) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443547861) (lf 8781713136357328388164) (lf 16443547861) (lf 16443547861))) (node (node (lf 1302683) (lf 98967589650476) (lf 1302683) (lf 1302683)) (node (lf 1548469) (lf 15838961772) (lf 1548469) (lf 1548469)) (node (lf 6510338135) (lf 7969786154746709934100) (lf 6510338135) (lf 6510338135)) (lf 3195139))) (node (node (node (lf 11208302727) (lf 3293511) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723173) (lf 8855401012569777553438) (lf 59927477723173) (lf 59927477723173)) (node (lf 119310502125765) (lf 9076428662987640897544) (lf 119310502125765) (lf 119310502125765)) (node (lf 13282160193960349040712) (lf 135252279214136) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 783705509597364358) (lf 94567664025616) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16174686381) (lf 9371909859828724056118) (lf 16174686381) (lf 16174686381)) (node (lf 16309215443) (lf 9003056017858387312648) (lf 16309215443) (lf 16309215443)) (node (lf 62129856716849) (lf 8781541988576371720240) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 87421443301523) (lf 117657945423896) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772813337) (lf 10403037198) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287332425) (lf 8707836057283482812428) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577781943) (lf 1062958372301406278) (lf 16577781943) (lf 16577781943))) (node (node (lf 1315106070263595045) (lf 131953073193006) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 17114341567) (lf 1107975678689460260) (lf 17114341567) (lf 17114341567)) (node (lf 12987084341976450695256) (lf 8781623037976501747732) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3326223))) (node (node (node (lf 9740205143286557491204) (lf 3375457) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1433647) (lf 109962706092076) (lf 1433647) (lf 1433647)) (node (lf 119311039013001) (lf 7674521149379438624776) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449976939) (lf 135253218738246) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389090457605734408) (lf 9371657637358869921808) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16308953267) (lf 117661971955796) (lf 16308953267) (lf 16308953267)) (node (lf 134704470319301) (lf 666609719254876172) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507057856721) (lf 7305793459875714990136) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7896026205551422750854) (lf 6715425574329711493144) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288703129) (lf 747682760227078164) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622493337) (lf 127552879132686) (lf 123709622493337) (lf 123709622493337)) (lf 135256306680024)) (node (node (lf 1324114369164140550) (lf 109964048269376) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 869299194305118384) (lf 972874286937866288) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925349) (lf 8560081966206000955414) (lf 1925349) (lf 1925349)) (lf 3178789))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3326245) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 15503515783) (lf 139650862661696) (lf 15503515783) (lf 15503515783)) (node (lf 1613893) (lf 96767426166832) (lf 1613893) (lf 1613893)) (node (lf 133056612319460) (lf 8560172038198548529174) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 13490004103) (lf 3514795) (lf 13490004103) (lf 13490004103)) (node (lf 61026049810471) (lf 139649520484396) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262142083443769480) (lf 108860778528776) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943787) (lf 134154378182736) (lf 16040943787) (lf 16040943787))) (node (node (lf 114908697059465) (lf 94567664025616) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864371) (lf 139654083887216) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311307415701) (lf 90169349013516) (lf 119311307415701) (lf 119311307415701)) (node (lf 1085498367919587504) (lf 882806690624864312) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 31337759301641) (lf 7084369463003828371480) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953526425) (lf 936833944576983060) (lf 12953526425) (lf 12953526425)) (node (lf 14564270233) (lf 7674737325460087685134) (lf 14564270233) (lf 14564270233)) (lf 134155989614776))) (node (node (node (lf 2483200005) (lf 3359031) (lf 2483200005) (lf 2483200005)) (node (lf 15637815461) (lf 139652339056726) (lf 15637815461) (lf 15637815461)) (node (lf 126458200129735) (lf 972886381565771846) (lf 126458200129735) (lf 126458200129735)) (node (lf 15906676901) (lf 101166210285606) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624500363) (lf 3539315) (lf 13624500363) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 116559910174766) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 7674674271766769500168) (lf 1712209) (lf 1712209)) (node (lf 69826572574827) (lf 135256305746036) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14161207443) (lf 8855256889685120040976) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 891797947497889800) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 8707601870102859120652) (lf 65426780905495) (lf 65426780905495)) (node (lf 1675403389523623988) (lf 8560226106682844512324) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 119307280490633) (lf 95668115193886) (lf 119307280490633) (lf 119307280490633)) (node (lf 1466539) (lf 1098963531296833558) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 101165002326036) (lf 1728715) (lf 1728715)) (lf 140204243271870))) (node (node (node (lf 1543577607) (lf 3506497) (lf 1543577607) (lf 1543577607)) (node (lf 7181017131) (lf 105563719991326) (lf 7181017131) (lf 7181017131)) (node (lf 48933703852101) (lf 1108013062084804712) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577798375) (lf 129754184122416) (lf 16577798375) (lf 16577798375))) (node (node (lf 81604190059559036492267526) (lf 3244417) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 106114751783085) (lf 9371900851529957670964) (lf 106114751783085) (lf 106114751783085)) (node (lf 123159329702032) (lf 891787501600555016) (lf 123159329702032) (lf 123159329702032)) (node (lf 1144046262788341934) (lf 7305793455477668479024) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 954862087250813060) (lf 9371900831738748370960) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 135801968418967) (lf 882790748511567884) (lf 135801968418967) (lf 135801968418967)) (node (lf 8191327264458147414166) (lf 7969876222341210996748) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826975260727) (lf 9076734941847163109446) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10551960982613777399830) (lf 116559775957036) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592287) (lf 1048603) (lf 4362592287) (lf 4362592287)) (node (lf 8523603999) (lf 7969876226739257507860) (lf 8523603999) (lf 8523603999)) (lf 3449251))) (node (node (node (lf 11208417415) (lf 3178833) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125925) (lf 9371729710346070769708) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614601) (lf 6124985639985762959368) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621357445551784008) (lf 129755526299716) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 9346855575561) (lf 109960827043856) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174817457) (lf 131954281152576) (lf 16174817457) (lf 16174817457)) (node (lf 64327403610181) (lf 7305550241306580729868) (lf 64327403610181) (lf 64327403610181)) (node (lf 70926084186161) (lf 8560262124484747264048) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 118208171548823) (lf 7084261376612771282968) (lf 118208171548823) (lf 118208171548823)) (node (lf 1405158271937314840) (lf 882790748645785614) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 12691792317210438467608) (lf 81373390077966) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9372058511608756486326) (lf 9076843033735778336848) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 15369347237) (lf 1474612) (lf 15369347237) (lf 15369347237)) (node (lf 17114325167) (lf 891803996086911014) (lf 17114325167) (lf 17114325167)) (node (lf 123709890961617) (lf 101165136543766) (lf 123709890961617) (lf 123709890961617)) (lf 3162391)))) (node (node (node (node (lf 1138823) (lf 3260711) (lf 1138823) (lf 1138823)) (node (lf 11879637157) (lf 131954818023496) (lf 11879637157) (lf 11879637157)) (node (lf 11953940565910847266820) (lf 972878684984377400) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7047258181) (lf 936831194455736342) (lf 7047258181) (lf 7047258181))) (node (node (lf 13490004101) (lf 3178857) (lf 13490004101) (lf 13490004101)) (node (lf 91277957943850287122169870) (lf 9372026947921477763116) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15705137290) (lf 130851011411976) (lf 15705137290) (lf 15705137290)) (node (lf 7315742765) (lf 134154915053656) (lf 7315742765) (lf 7315742765))) (node (node (lf 114910844559501) (lf 7379481334988652527632) (lf 114910844559501) (lf 114910844559501)) (node (lf 64325255864357) (lf 9372026971011221946454) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470204565) (lf 107761535320076) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085497268139327664) (lf 891813889879621688) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 48929945329673) (lf 7896071238244798824472) (lf 48929945329673) (lf 48929945329673)) (node (lf 516157) (lf 81372450611220) (lf 516157) (lf 516157)) (node (lf 761931) (lf 82473304375316) (lf 761931) (lf 761931)) (lf 16376496316))) (node (node (node (lf 10000343173) (lf 3522871) (lf 10000343173) (lf 10000343173)) (node (lf 12416589961) (lf 94568603549726) (lf 12416589961) (lf 12416589961)) (node (lf 126458200121478) (lf 1107994370387132486) (lf 126458200121478) (lf 126458200121478)) (node (lf 1892455) (lf 118758396592166) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743109) (lf 3342711) (lf 95117487743109) (lf 95117487743109)) (node (lf 62125695688749) (lf 9372026949020989390894) (lf 62125695688749) (lf 62125695688749)) (node (lf 7584096337) (lf 7674728314962298044424) (lf 7584096337) (lf 7584096337)) (node (lf 13503521126143666995246) (lf 8560172045895129923620) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10182981044251920580612) (lf 8855301925681393827856) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 65424767508503) (lf 1071941932593037320) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748167) (lf 7969741114352389636108) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662517) (lf 8707836088069808390212) (lf 16443662517) (lf 16443662517))) (node (node (lf 972861642219094152) (lf 109961766567966) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575925) (lf 11812429872) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 118757188632596) (lf 1810525) (lf 1810525)) (lf 70927023743073))) (node (node (node (lf 2617368583) (lf 3195205) (lf 2617368583) (lf 2617368583)) (node (lf 11745452171) (lf 9371846796239801221150) (lf 11745452171) (lf 11745452171)) (node (lf 48933166948361) (lf 135250333139062) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 11812208688) (lf 16040911047) (lf 16040911047))) (node (node (lf 87420906365063) (lf 7084234350616960499728) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879702673) (lf 7896071254737473241142) (lf 11879702673) (lf 11879702673)) (node (lf 1080987069898621072) (lf 936823497874341896) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 70926084202605) (lf 8707746005082144538672) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 47830836387863) (lf 95667712540696) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925158) (lf 1044920335097200652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 7674737324360576057356) (lf 1777753) (lf 1777753)) (node (lf 17114783987) (lf 8781623065464292442182) (lf 17114783987) (lf 17114783987))) (node (node (lf 855771350710796430) (lf 98967723868206) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341879) (lf 828752501791981604) (lf 8523341879) (lf 8523341879)) (node (lf 17114587351) (lf 882786899415564308) (lf 17114587351) (lf 17114587351)) (lf 3211529))) (node (node (node (lf 1122313) (lf 3539287) (lf 1122313) (lf 1122313)) (node (lf 130304812884133) (lf 8855247897879028072492) (lf 130304812884133) (lf 130304812884133)) (node (lf 119311039013061) (lf 7674512142180183867400) (lf 119311039013061) (lf 119311039013061)) (node (lf 16175145189) (lf 13154385988) (lf 16175145189) (lf 16175145189))) (node (node (lf 44531361898505) (lf 139647641436176) (lf 44531361898505) (lf 44531361898505)) (node (lf 3691421747) (lf 8855401031261475225664) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632900) (lf 81373255860236) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 70926083956785) (lf 8707908134668730171440) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 100615985488007) (lf 9371657641756916432920) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416639157) (lf 1044920335231418382) (lf 12416639157) (lf 12416639157)) (node (lf 119311441764505) (lf 91268994875406) (lf 119311441764505) (lf 119311441764505)) (node (lf 16577798361) (lf 8781713147352444665944) (lf 16577798361) (lf 16577798361))) (node (node (lf 99517413499013) (lf 139650057355316) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806208975238779568176) (lf 1071947981182058534) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 123709958095056) (lf 118757322850326) (lf 123709958095056) (lf 123709958095056)) (lf 3522841)))) (node (node (node (node (lf 1089541) (lf 3391789) (lf 1089541) (lf 1089541)) (node (lf 12416589991) (lf 1835104) (lf 12416589991) (lf 12416589991)) (node (lf 125357748953220) (lf 936856485035114564) (lf 125357748953220) (lf 125357748953220)) (node (lf 7852564549) (lf 96768029491236) (lf 7852564549) (lf 7852564549))) (node (node (lf 13490135177) (lf 3309929) (lf 13490135177) (lf 13490135177)) (node (lf 131403519221903) (lf 100067235512366) (lf 131403519221903) (lf 131403519221903)) (node (lf 7315529797) (lf 7305703361494888349704) (lf 7315529797) (lf 7315529797)) (node (lf 132507057873069) (lf 130857453863016) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7674638247921714299016) (lf 8855220860888101011472) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 99517816152213) (lf 698136016694919176) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 127552744914956) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443662547) (lf 1044936277210497080) (lf 16443662547) (lf 16443662547))) (node (node (lf 10330573028832560988180) (lf 116558433779736) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 94905178124558540946620442) (lf 747682760361295894) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 104576584825608356753915930) (lf 6789077440436839301140) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2089087))) (node (node (node (lf 11074117765) (lf 3359035) (lf 11074117765) (lf 11074117765)) (node (lf 828759099600830600) (lf 6715425577628246376478) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729259987013) (lf 1071971070926241872) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 135251071254566) (lf 7047274535) (lf 7047274535))) (node (node (lf 94567463469188) (lf 3416479) (lf 94567463469188) (lf 94567463469188)) (node (lf 35737416605713) (lf 7822284277342989189172) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843385361) (lf 8781532959386884407304) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192058031) (lf 7969876236634862157862) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516071190661) (lf 7896107262643771342864) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855638) (lf 698136016963354636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 7305703363693911605260) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443547861) (lf 8707908145663846449220) (lf 16443547861) (lf 16443547861))) (node (node (lf 972878684850651272) (lf 131951999451166) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953559213) (lf 13959913552) (lf 12953559213) (lf 12953559213)) (node (lf 1843421) (lf 135249863294996) (lf 1843421) (lf 1843421)) (lf 1729453182927241280))) (node (node (node (lf 4765048839) (lf 3211591) (lf 4765048839) (lf 4765048839)) (node (lf 26941055082509) (lf 139648580960286) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874249) (lf 7231754255613330292744) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 118759604551736) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938911367) (lf 8855121781696298680336) (lf 96217938911367) (lf 96217938911367)) (node (lf 132503030849681) (lf 131953610063926) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430150867) (lf 972852294893371400) (lf 14430150867) (lf 14430150867)) (node (lf 62129856913457) (lf 7969885249331675054128) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 47832447049751) (lf 109961363914776) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 85221547442188) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348809) (lf 9002947933666353479692) (lf 53332287348809) (lf 53332287348809)) (node (lf 17114783959) (lf 9076843028238220197958) (lf 17114783959) (lf 17114783959))) (node (node (lf 8191210140077751713934) (lf 1425454) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575607) (lf 1044925283906158628) (lf 12953575607) (lf 12953575607)) (node (lf 70925010280529) (lf 8560226080294565445652) (lf 70925010280529) (lf 70925010280529)) (lf 3326217))) (node (node (node (lf 9739988966106397196292) (lf 3391835) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8707655931444491223180) (lf 105564659515436) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119310502109321) (lf 6493929528659879837704) (lf 119310502109321) (lf 119310502109321)) (node (lf 1974505) (lf 129755660517446) (lf 1974505) (lf 1974505))) (node (node (lf 44533509398541) (lf 7084261372214724771856) (lf 44533509398541) (lf 44533509398541)) (node (lf 12148170899) (lf 9371900862525073948744) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400518164) (lf 7674512144379207122956) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192107185) (lf 8781713125362212110384) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7896026205551489900690) (lf 7084333434206809341976) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1515703) (lf 698140415546802196) (lf 1515703) (lf 1515703)) (node (lf 119311441666201) (lf 108861181181966) (lf 119311441666201) (lf 119311441666201)) (node (lf 16443580601) (lf 1062977063999078504) (lf 16443580601) (lf 16443580601))) (node (node (lf 1368103) (lf 116560447045686) (lf 1368103) (lf 1368103)) (node (lf 11806492703664705568816) (lf 882802294390292528) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 942181) (lf 10067378198) (lf 942181) (lf 942181)) (lf 3473695)))) (node (node (node (node (lf 4630585349) (lf 3457327) (lf 4630585349) (lf 4630585349)) (node (lf 15637880999) (lf 123159530176596) (lf 15637880999) (lf 15637880999)) (node (lf 1468229559387750471) (lf 1098986071620747332) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 16443580645) (lf 130852890460196) (lf 16443580645) (lf 16443580645))) (node (node (lf 9597722763) (lf 3342703) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 8855301942174068244526) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12249124504285802479684) (lf 8781442887394336833544) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16175177901) (lf 135255768875116) (lf 16175177901) (lf 16175177901))) (node (node (lf 1543675923) (lf 8855247882485865283600) (lf 1543675923) (lf 1543675923)) (node (lf 134702322458773) (lf 738675560167014408) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254343) (lf 9396289548) (lf 65426915254343) (lf 65426915254343)) (node (lf 2007157) (lf 8707755023276515573828) (lf 2007157) (lf 2007157))) (node (node (lf 119307280507029) (lf 9371900836136794882072) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548443) (lf 936833944711200790) (lf 1548443) (lf 1548443)) (node (lf 1810587) (lf 8559964871516177481748) (lf 1810587) (lf 1810587)) (lf 115457138711704186634616894))) (node (node (node (lf 13221798021) (lf 3350935) (lf 13221798021) (lf 13221798021)) (node (lf 1044936280432230536) (lf 7379517371482252951582) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 44535120453641) (lf 1098997066737025112) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 108863462883376) (lf 7986798663) (lf 7986798663))) (node (node (lf 17043571204103) (lf 3441023) (lf 17043571204103) (lf 17043571204103)) (node (lf 11216124826914795126800) (lf 123157382692916) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709085524113) (lf 7969885227341442498568) (lf 123709085524113) (lf 123709085524113)) (node (lf 1144046262788374758) (lf 8781713119864653971494) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 954846693886673028) (lf 123154966773776) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015777091751) (lf 738675560435449868) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068487) (lf 8707655913298387664908) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443547829) (lf 1062957272789778500) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269907) (lf 100067101294636) (lf 1269907) (lf 1269907)) (node (lf 1548461) (lf 15973179502) (lf 1548461) (lf 1548461)) (node (lf 8523620447) (lf 7674674278363839266836) (lf 8523620447) (lf 8523620447)) (lf 3219847))) (node (node (node (lf 13355786375) (lf 3342663) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 9371909846634584522782) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147973) (lf 630578723212591112) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621357445551800420) (lf 108864805060676) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 783713206245908618) (lf 95667175669776) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 106114751766673) (lf 109964048269376) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134419) (lf 1044909888931430408) (lf 14430134419) (lf 14430134419)) (node (lf 70926084186217) (lf 891809491833110576) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 100615582834835) (lf 131951596797976) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558553) (lf 738675560569667598) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287332377) (lf 972854493916626956) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577650871) (lf 1071965571556163654) (lf 16577650871) (lf 16577650871))) (node (node (lf 1315106069726666756) (lf 139649654702126) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 12819292335) (lf 90170356400164) (lf 12819292335) (lf 12819292335)) (node (lf 12987084341976450695248) (lf 972858891963138068) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3457297))) (node (node (node (lf 9740205143287027277830) (lf 3408225) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941189316623) (lf 8855337969871575646252) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035209) (lf 8559964864919107715080) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 13288603718) (lf 16040960235) (lf 16040960235))) (node (node (lf 79724190736521) (lf 6420241635954756255760) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308920467) (lf 131955623329876) (lf 16308920467) (lf 16308920467)) (node (lf 117112149942421) (lf 82472767504396) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507057856689) (lf 7674728341350577111096) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1253401) (lf 98966247473176) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 792718756500865044) (lf 12953526453) (lf 12953526453)) (node (lf 14564368585) (lf 129751902421006) (lf 14564368585) (lf 14564368585)) (lf 135256306679992)) (node (node (lf 12282355879) (lf 1572928) (lf 12282355879) (lf 12282355879)) (node (lf 106115624304824) (lf 1044931880975925296) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990885) (lf 7305739397988488773654) (lf 1990885) (lf 1990885)) (lf 3195173))))))
set_option maxRecDepth 524288 in
private def p33654 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x129612482c705451286250858f094935a62dc87330f2926261ee87aa880b14ac3e387f4828f1e443c987150c46181a0a0c141001a051a201c4050732100a44dc03d08291efe3e787bd800e1efc3de48718d0a123a41ac0a101650d960348364900f1d3c3d485a10e391fb62ef87a10f833e0c43e47bb858e3eea3a3c8b10fd90d962a18653085d03861f387ac80e7188420940718dae18c43324005808e0124025804501ca01cc03880f501e61d1c0028e711aee37ac71f8e2b05260d9431780e08d5b18440ef40e1843639d4000820f042e3864729861101c10d96021821b1cea000410b820d1ca6083c1a58e191cfa184431980e18cc6224444a87bf0f821ffc41a81df06ca094c12f83eb1cee1c04176400581e603940238049008a010c0028b931ad2378c6f282930cae03842178fd10ba20f840e9400581e603d40728049008a010c00286ad1c8235e471688070f751ab600280f300e201cc0728049008a010c356880710e238d43278e150856116c71448718086195c3dd8d810df610ac361845b0cfe35d424e8d7e900f201c6b782971c69201e14a82931b011ab66b88e251c920a6c3dd400581e603d40398049008a010c00080051c8235e4716829304363f4474183410696083c3188e551c36184440386631cc222443df87ff03c20c0c186830f1b5a3a1c090803d0a1e050c0cf8784800b0394024804500860014356889b10e2086c3dd8d7c91373fd471848718526086c6be46ad800a1d1c038807301ca012402280430d5a21c46b78e1501c238a422d842902e2059c4c4487181ca010c32b88710f773f4432b80e102e210ba356c631000a03cc038807301ca0124022804304fa35b470a8fe108b610ac80186531c6638dc33e86cd0c16199c44787bb11361ab43cc8e389adb0a4c32b804310e310ac22d8d75100e083c6b6400581e601c403980490096010c71286571fea3fe4217842b1c8a390c28e845b0c6238f44038871000a385c27284e71b4a392c090803b063e050c808816b1fa9142e1f187a689fb13f428585ac90e30004438501b85fa0eb280cc465202f192421648339ff620ca80ac8b3111d21ce3e088730ac9404e0908178a017227441a474781e6011c024804500860cac80587471ad2378c6f282931fa1402e19580f301ea01cc024804b008a010c0008e711aee38fc7158293041a17ec300862f0c96083c73a8e190c22198c44887bf0ffe077c129825f201639da3a3c0f301ea01c403980e50092011402190131c5a35bc712874701ba002c70a8e2908b610ac7fbc5fb082d38560218ff91c5e3fd471880e51c2a38d4327842f0a863fdc3198e368e8f404c024804301ea38b40228d6f1ff238bc7fa8e3101e63894038807301ca09f414b8e351c2a3f8422d842b2006194c71987471c6d38560218ff51c6218c40728ff7085e17ec300849d100e38cc70a870104d61a8a7fbc0431fea38c4307851d093a198c7fb8e32a0270cac07980f5008a010c7e890131c820a4c6bc501380860cac7e8865701e6012402290131fc2116c21550138656010c7e88073008a404414a82930436083c6c08d7d100e35b2808c65701e601cc02280431ae20a6c7fa842b085e392472284630a86201c70b82110f09403e01f8014a01b135c2d6500b8e021a8a804c4e50ac9401e3128412a00b117c7f950038e021322800c88b0cc53ffe12482729ffb2dc42d6488b9ff62242428c62d007e105a3a3c6390c161b3433e8663111e1eec445889b0bf21d1c356412f90f62142002c4e9000a00040974ffb916a1ffa7fcc53908c610a27fbc8950e021f0426588730baa159a7fac4651fe719242154ff18a72118c2164fef80760c7c0a148078c62183c0008663015622640ef87c58f8a201a438c60f0cc61f8e7e0840e825f159443888b50fc604ba7f6c0ab13953fae44e88729fd3195c14f4fd99f7e2d8a3e5c7fb0bbe1f2c44447f19fb21fc27f3c6a505453f9631386a29fc719fc35f4fe19aea38f41498e289fbf083432886550f593f7632b842a9fb704840b94fd9917621f27ebc135027200527eace3f1fa238927e9c657085d3f4632b820c9f9f0ee420047e5913a1f92463c8ad118d3f3645a884e9f9721f4435c8bb10d521b645b88168f8f1f1c4364fc990a221ec4024fc78cf612227e2c3890cf61e127e1c6631f83213c45a88909f7f06f40e080da914322843784fbd84920a7a45cc6030c0a1afa451c5fb0bfa1afa450c8b9117622823e4c7c911453eee1db83fa9f730e1c1fd4f8186fa3e027dbc24904f13e8e1e18fa29f6b1f243ef80fa9f67078c1dd82729f63049c0e94faf89a614aa7d6c2bd07e93eae17a8fa984920eec1d64fa78256065a7d2c28f072a0cda7d1c2ef066d3e861ba81b49f3f04ec0db4f9d837a05940e94f9b8c5210627ccc7fd0d8f22cc40446c58d8a180436340df81be003c0704f97918a0fc4424c7cb10913e563dd888b0bf1230646087a09f270dd4042816903692306460881f914a207a40ec8bb10393e4609080149f1f06f40ea4f8d89ae14527c5c1bb057a0f1c1fa81c91f1321047c3c8bb0fe13e1646187f9910e1fe27c1c8bb11710dee1bd8f81876a0fea7bfc5f9111e22cc44543f987ea0fde45c88bb10810e3e1fc838f07ed178e0dd85c1078e071a2f0c097036d162e2f1858b0bc13df61af83c307ed) (ReplayFast.packedGroup 6 0xe5a3dcc839072d001e3dc80068f871f0c00351518c9e109a871c05121c5433e02b90cea0db1854836505180ae4142840c5cb2101409601390248f770f643dd4ff980d23fe27f8c0691fe104a60df812883a306f40e841d7837a075a0e7c1bd039d150e32985428ecb0f8c3b24fd180d63f428a7c3a707460d3a8a6c4d70a89452e0ae8014a29319548a447ed889a1fb28a4c7150ecd42fe31b913503f909ee09090be84ef09dc1ce827aa28f1184215514580be10ba897c44d225d450e3de8890a2830274064513f805244ba89ec05f202b193c21548098c6a202480a907ea27718948774fab87be3eaa89cc12502f1215618181429013202442a81fd08460cac28e8178a07301c41409038a26f0a0436b903a9f8305e400980dc81c3173c07048af87d60d9a3f6c02920223f0489747eb8b7e1fb23a6c74d115e1faa89ad0370cc544ce00580dca0df183c31a906ea127194c849513189de21fc434c8b710d144be30790a8a25b0124331910d22353f4e0348fd2a2571c5c2d69129824e138a83dc06b1fa51436286907aa24f18dc87851258c6a1082891d0e30516431a890c6352171447e073807aa23b019c1a59064a237006c0c7807ca233148421151178dd6199288ac6372195444e30786310dae1982888c0f300f5443e306907ea0cf1f5c8338660a21b419c3eb510b8dc6198229fd04500ed14ee29f853aa2131924218842a88d301a4234454380d2150c21647e980a61fa2883c649220b017c21547d991661f62410c821057d433631090cca207172c2f750cd8a0e433241bc8bb106e0e5a880c3dd080121662908858a1ff187433f86f30d4543f630286c290b3190c42c90fb865a433a87cc1a721ef00bc04c50f58c9211b4215451b8ebe0d4a28bc5170b36146a42cd0bd08451f6e06487db10b143ce2fe86c29043208440447e791661f9a878c32d03f943be01c8416a1b7012c86d807ca1db0c6c0a0509d823e056a234c64908d24272875c27d01b943a619990a3219e42f685e885ca1cf187401c90e588be105a29dc53b0b59438e31d8420a1c31d3c30350df8de64362457c83f115d020604f810101b901fe33f86a2800301fc0008080a1bb007c20750db8fae20fc42f9050a1b319fc3615013833a404a86bc6f30c8a1b0a86ac2530d4540fe12883ac909f40fc42750d3803e40aa868c64908d210aa866c03d2199433e32181fca19b11d420c5047830e0cb4823807ea19709fc0fd50c984fa038a863c85d217a07ea862c0351f7522661f485d303a520c644b866290272264409480f865a0c44418880ea1870024314850508314306283813ea17f0c6c0a150bd90f6204285dc26d016542e63eb883f10be108285bc64d0ece42d630286c8a167408444750b1850207ea815c61709ce103a2a6c4612055152e2a585a10a9942be0358fdca15b135c2a450ab8e2a18a430350a989d2103a853c6290a0a40b2852c333101d226641f88990cbd349600e80191a49428e31f85270845428683f804b112e1f5603e835590f61f521a9c35307420d5284fc02d01fe41a2456c27f03f6031c40687db915a1f6a84ec5390859426e006800902e542660048174913b07ec822807c901f18dc02981fc8fd3047c0c1832d03fa056c407889d0fd1425e032842a86531d5c3ac8176864f0ca41cd8326a12b059c2e88548a12714dc21350918b32423e1f187a882f705ec6d3818f1cad05ee0c681931b5d05de0bd801102ed142e3ac850aa11b3aa471183151b71422e1e385c11c5942268448daf1cae060c6f75089a112369c0c58d8ea11306440c28de6a10f048409e5085897a420e2c185f0a1030e643d54819914a206240dc84b103541fe31a8662a0fb18b40fa507b89fe16b283cc6c90e1107561cf83990b9a075283bc3e107ca083283ac3df069941ce090817492df1ebc4b748c1851e1e244605067907e226240bd067102d41c682f8666a0df417c331506d8046097c0ef506b813e0372834c09f0165419e45b88bc9f6306f47d885aca0cb195410644a587b21292831c2d90be70e2420145f18be616642f8483d872e212c41e5061866e22c645f882b916220aa82fc88f2042108282ec38907f5416e04f80b0a0b3070405848b589b21c72454c891116a22a282bc09f01b541561258014a06b012c81a505387b20fea828c643084122ae02b84228e4b1c94401889d1155413e17a83aca09b0e7c1d58272a09700f409f50498ca2181a823c1fd208b1b1c3e64533824e14cc2715043845209ca820c07b0fff1ffc81fc8b50f9d40f64498825915a209281dc661207307ec81bc6c7111d2086459882090cf40844335035884201ec819c85511661f32818c0110026036a817c249053940b623b902b80661062814c6070e3216b2813c3c507e14096011802b19e5408e3fe90219166215280fc05b01311c5e38b85aca03b0c34308802703c14046307844d0cc520c61b18809116620c27f0cfe101ee03a46bc4fe199c603c46894fd58e821e427ddc121027d3e760e983e907ca1b1205cc5d307d21eaa05ac0b5001602e207dc4b101f53a1e1f08f9c9c5b38b42ee47658b9e1d943d44e4b83760f340a681c69c671d3c3d4473d8e7a1cb43034e318bbe38b61fa8e2b910a221c42341d3837a074a70ac3dd0b961ea432683b90b6e35fe3c98d7d8cfe051a6b6c5cb1311)) (q (ReplayFast.packedGroup 6 0x188c351860510ee1804938841324e61d9c93a8b030e962bcc57f84090aa63cca93ac3b90b6e1e443bc925ea4e717242b885eca4e30ee4937c5b724db1ccc3c8526b85a649a61ec8400a4cf13ec2d652658e961e7a92ec5c924b949862bd9260a4c7034c88552618b6a17b292fc2e5080549762b585eca4b70b942f9525981a60a8a92bc48f0b59495628a851124a700f488b5235807648d2928c2e5249f0dcc201524d82921d0c1a8524b83fe0a723efc069085103ee05580c1055a072407d87df0fed40ce02484430c8601f48198422a493186c8dd5073833641ca8aac46d22a9491e8e9830f06c5491602280ed00ed490e0c691b90ffe00027c8c0611f21490607c8000a47f190c0fd523da37603cc820523b86aa000291cc063233548de2848feea46b048c09e52338c2200743e787cd1ff61b1c35681e1227e0ecc1218396a463007407990412411207e8cd829b02e2038a002c07d000a00021cbc637009244fc0fe82ef07960a3c40f8396a45f18dc30886ed0cc148b60729034a457172c3d4512f80ca4052427c01b2236213c8974a4d89da2932914c62d08de43ba913c355244b225c911c6370cc5205631b90108f7b02740fc80c702a61ef2142c611003a18dc02287cf0f9a3fec36386ad03c2221c89f81fd05de0ecc1428289106e205413250fd8c0643f270ac01b089e42a20acc7cd0fce1b1c3e7832d023e07e470a8158a4430c340ed51ef8c5a47ba90fc619062a01dc90ec7ff03c1215630d8854a43717447c75219823602d290bc035231948561f68366a42700e420a516788ba459a908c0ed2069483e306920d8036063445d520b8a8210ba904c6112375481e316803f083548169008000a40701ec900c355235547fe31a8445003a47f63088534a3f7006481a51f9803e01f28fbc6cb0cc947d62d6812309c547ce30886310dae19748dd511f8032011488f51f18a7211747d151ef807e1062833c0190c6203d436a8535a0ce01ea297c5350a5e16b2098c13103c147b6149808090630d5441851eb86aa225c03851e9832600028f3c45b21dd4796283889aa3c718c436a9070a3c3186c85451df8c36077c1299068a3bb188423890eea2b300f48ac51db8c424392858c63d216147660359004a3af18f444251d3861e474a8eac0691fe5472632491c8a39b18f400c80e72399474e30c81e0906718ec00c80f520691f9617a835086c720cc1b141318fca04c27e4c4e91f91474631e81faa39f18f402480ef239b0a2c8e5c07b208a07ea8e4c465212d471e08480dca38b0114871903300f1470e8998098a3831bb421e8660a37f068c80f51bd80b203fc04f90eaa377008c12b81dea37300a48dbc30d03c143c602990f0a36b14e48ab51b3a34622428d8c2f507be0d4281ec2bf207a19928d7c13b1f1905860b081288cbb3fec32e51ad8cae451a8d5c8970cc917ae2d085eaa35300ac30d90a9061a1f1642987c503c13f2630d81df1f92103a0a5c14b000d23e649b88d1029e23e2439d1190a4221cc42d51a78c6e469680e86112001468e7fd81e09007017c87a47e58fca200a8d0c02b0c2219844488ffb03be467e129909e90ab00ac20781e109ca2152757c6371d5d20a63dc8829066d4676024911aa2db1b1c87590cf002645b2863c64300ae0a0486350eb8c86015c36390eb03f5466e14d91998ca208328cbc63520bd056608f818302b1446602a9118a32b177441c887e8fb7014487182830fb5464e17a8320a3230bf445a518f84a2181a32ec8910cb94636287841aa3170a0c48851898b42144a8c3c8b90ecd46162db878ca307183432e512780a6449a8c0c64f085d45fe1bb81769d5f44543768eae8ccf44543768666a2fb223c8bdd02120a1199e3638666a2f30fa48bbc5d31f1d45d63078662a2e7223c83f51718cfe42aa8b7cfcd112240428b6c32b02f145ae306866295a71bb43324a4d8c2e103a51fca3f149a05345694a3f82a2053c51f516982a2108a8b3c5070831459630788b6a2c70e641ab51618066188420b50bd865a42f28afcaa902ae2a5a333c88f0ccb199c2fa8664a2bb17340e8515b823e008404e87bca2b3143c7cd515780be10a28aac05f202d454e2e981d69d632f4c2d64eafa06e44da756ceaf1d62112475647e3a26e183c01487e2a22b013c88a513f8c6e07ea89bc60f0cc1219e327842c897718d4376842110ce12ea85ed051217a433a891c7870e2a1e12757c43d08663aba850c0512141431e8639050a22f189420b510f87c2442e2e68f8ea1f719147f150e98b421452850d0510c8609fc8634fa38cae10b270ac0c30f7922b602788ac913b012444e48bb888a428245bc637226d22ce305910a914f18dc88b48a58c76448a42cc05710b12236220910e910f011488a48858092432a43dc05721d121e602b90fa90ef38546b641c98376072243ac35b1f45071e0dd81c6838b06ec0e2479d8f121e723d1c7890f451e7e3c4879e8f371e243cd47a18f121e82425c44d227d20be425882e8ff7212c3fd47ef90961fba3f0c84b0fc120fe44388848fbb20fc3ee47d7907e1f5a3e1c87b0f85217643d885c90c7229443147df914a1f7a41cc8b710711ee645b87b890c322dc430483b917620ea413c8bb104d001e45980068e27229c38945f9911a17e22cbc8790b2d20ee43a8596907321dc2cb43979076) (ReplayFast.packedGroup 6 0x4c945514c1380ae22da599c09d01d21f6a598c7a90d7d0d0e29b842e80832ebc0df81c100820d0c58a8b25201e2c7c90491f31ff62cbc44881c1037e403c58f86110cca41fc3768b2716622ca21a1cbb3175e4c7c1d581bf073e0704807827306862cfc308801d1666224444b8ffb06aa0784986830302fe06240c78b3b16722ea601e9086966707040df900f167e1844332807120fe1bb45a88b4916962cc622d901486871894599920916623fec1a18891174f1bac3324b3381e607040df900f0c4a2ccc1aa88970cca01c43768bd925e2386a599c019037e06f4002807b02fe064c0c48049179e2e549978bca96631844904888b26c90d0e00c9209246247cc4028ffb009601241aa88910cca1b2c35183430cfe30aa40fcb5517ba48c48f98049008a31245f9933716e901065d78041263d0d0e40f864f0ca63122097c04b0845010602087cf06aa3f3444b866518964042020c12f003e313430780411f9a2244332911320224d9483f86eb0c5e18dc609881f169230ac6178be7223e0d0c91c8b68903f153c2d285a9038210bc5988bf30a9231245aa881f223e2dd2598c36517524dac5ab4041803e183c203884b081e40ac2728bb1166603cc002807b02fe01040248bf121da2df2020cb33000a06240bf81bf03820844598804100292cc60de8b3096672ce45a9831b028205fc0ce807d008e2cea598cfdb02820c6c5d347ed837e00ec09f412f989a2c5459187ed0c5e18c43198637165e2ccc5908343041a48e4108827d162e2c7c0748257241240f4402812f18951fb6012860f037e198c3f6889116323f347fd840f205649242728b31163e0c6c01d8144989b183c0df8c4f0cc61fb444888971f9a3fec1aa8c4d162a2c640129249081e40ac58f84e5166200ec18f8144989f313c3e78891189a19943758b34989f06fc0e08fcd1ff6212c6258665112e0d546268b151632492458f803b0029313600f8193000a4c32625c6370c6618c43758b3521a6313462786230e2a312c5fa936d8cfe41229b5c18900094da60df81bd0a7205d29b3c60f0c222fdc01f8bcca6cb18cc331536383de09ca9b0c62508de105a9afc04b26bb064c03e535b853e038a9acc1e50d454d5e1cf859f0eea1e429aac7330a294d4e366865ea6a31ffc03b533da67a41b29a7c46320294d36023818100ed4d2e30a86e30c6a110432e906ca6932ed421b8bbaa68f10c433253458c864c729a1c04b0dc6182c22286350a694d061a08c0aa67f10c422b912f18514cf6402835500094cee99d8c2508aa309a99dc43f088630ca99cc3ed14f14cde0e081bd0536038a99acffb10454cce1a0909aa66306fc0de817f031a06045e78b95265f0d040b9532d8b824bda995d10d00f54ca602490b0a62b07040de9314a64f0a0c07482bea64b4c94141827f17dd4c962d585a50b3e16a45b082811ff94c8e0e081bd01c54c865f2827f16cd4c7e1cf859f0f254c760e081bd01c63efc13e80e523954c6e822807aa6330f1c1f95317837e070400a5315820e0362989c04b0c6a183c418807aa6231974356530f9ff6224432f530d838206f4000924501ca036c59b41c5829e07127eac5b9077a3f52985c1ff06ea08fa421c82b10854c2618f92e8a60f093c15153058d361a543034f7f8e5e1cfc30346938d261a3c7bf530387c217440b881d2a6030f840b281cea5ff17440b381d0a5fb17440b381d2a5f70f840b781cea5f31f8444452f783924bd63f885dca5e73c9c66584391e894bc637a807e9eff3dfc33052ef8d02123a976c2cf023513ce269855509e54ad604882e925694bae04882e902394ba631581f4a5cf19dc3c252e5840208da248c595092213c2971c3e725c31d5c152c5cf0f510a8615283a305414b7e0548114a5bb07fc1a952db8d724b5a96cc1ff229e0a7a96bc3e70f554a362c2928ca5ab16dc3c952d3870e4af2968c38b07fd4b3e1dc8792a5770f6495d52cd818224ca965c3b506fa0ffa2a1c5431f460d3a964c3d50b8e1e82963c3dd07fd4b1625788a09f030f647c04fdb8682019c7ed52c3855e4a0a7f3c0bb1fcd4b061bf83fea57f1d643d4525d8b6a497295ec2e708054aee16684009f030b4c7c052b984860abc13252b78d72142a95ac38d0cee0902959c5850be14ac61049074a55f1a7434b8606a55b0f243cf52ab85c24402948c5b7077e172c1f187930f521eac34c9290a52b0efc94a52a5815e4a92954c1e306414a9e35487a0a54b02b400a52a38c4a1062950c74302920d4a94fc3bf253b16dc3c848b191621e7a94dc13b0a294a662e585eca52f20ac3fa52958b6e49f2949c6b907ce0a7c03182a2a52319340a3528f9f061e82094c4db02514a3626185f0a517078c1915269876e0b1c934528989ae151a43bc4c310ed4a1e2db9272a50b04ec19252838d522282940c38b080549fe26485f0a4fb1a7c3c948a191421e828c3c64d230d49ee1eb837307f549de2e68e86a4df0f5c1b983fe94670f4c1ea8a32a4d70ee4935526387ca498a799c653084d21de9288ad71e662bfc43b83b724dd3cce43b83b705be440458388770b6e0b7c25f8403076e2bcc3c887930d421394209840924e60e2c3b68779160649dc3a58f32a4f3172c930527795e62bfc2b0899aa4eb0dfc20152718e6a1e4243bd25115ae21dc58383b9097e49442db87910f26))) (q (q (ReplayFast.packedGroup 6 0x14de21890150a6e11642288445261914de59384371649052e98f83430cfe010421883a90b521fb4312814b165210f42298b271656193c43385370c0e104c396871c82970e7c1d581c1037e01043f6900f04e60d0c2188baf037a116422b8445202230cc5a58d251c36309412b9209225e219c3fe8805022e2dac29c835511e202740228b9f029649121a1c041037e07041a187bf201e1fb63f6845108ae305a3f6cb2908922c923dfc34300822ebc0e081bd0f7e2c545978b1f16521b5c12b920901ee20044129327057e2c5c13e811d01b11efe0df81c108b2114422b84452022305c6198b4b1a4a30dc70d8c250dae095c9048801100a20941aa82bf05022fa48f88015173e00f49a68b86868701042188baf263e0d0c3df845908a211143f68b4d167e2d1c5a4801d0c4a494c2098071167214146268b3716a6011490f817f03024daa3f6c3710cb63f721b8c5ab0b4a167c2d48eb106e230aa3dfc343175e2c545978b1f06e31b5c3188611261e48221a1c04108622ebc0df81c1201e0d0c58a8b2f164a1b5c3188437089a2c9c5958071162e07040df801500762c6404e900f164a00943078ff91636013408f91430cbd0d0e0e081bf201e10c45d7845908a2111460c8b47182a0064079801500762e0c0388b67013a01147fc8b9b269a047c3df407187560e940e081bd01c63fa484b4041975e010458e80710686207c00c80f312560dc49bd87ec86e324ac58e804100e22ee41d583a5038206f423183710856195c14f80e30225313e5b88b8d174a221c08f818117de056c195820c986330f48898c18974f01140238b6d1fe22d6a3f6c0f3003207040df900f037a30ac60a91130c1e224444b8fcd06aa103c002807b09ca05fc02480470fda2f9c5ce8b8502e606349a0492b808201c41a18ba7163a2ebc40f931f125607040df900f261a19fc31385a5074a30c4613864f0c0e10bc35f87610f5130c633f80f30c4e4d3c61886eb189e18bc31b86c317ce09f414d8b69223e1f4441290d5057d4c3660c934f18292e9e58e8baf008201c41a1881f01e600640e081bf201e012c03d8355112e4c345d38c22a61b2c745d7804100e20d0c40f80f300324c4a8cdc355112e45d240fc1c1037e403c5d78b4d168e207c8cd8b50903f2ebc98f86d7103e4d928cdc01f26190d0e0388baf163a01041a186d723362d3459f8b51003a4c369a78b49103e4dea900c62525e1466e5d783430dae01c458e80412402466c0259231175548065d7932f269e2efa1a1c071175e2c74020865b06860064079920123364c34997d37517a94c362318fdd9fba08ea900c635009643b403d8bd506aa225c33091370c1218345e88bdb23ff11bc624c50508250d0e5d78b4d167e184400e834323fe207e0728fbf18990d0e5d7934f16a20dc431880e50cc244349864071975e2c74020931f202201c45a68b4b0dda4cbc9b28b3f0c2200749868355112e198431786330686207a038cbaf163a480403893790dda2eda038c1c1037e480498f862712560054038867f26b101c60e081bf2402403c5d78b1d202201046249377175e010458e9011240231243768070a6df4da45cd4c49838206fc8078c33186e305c36b8c48a4032ebc58e9011008247dc8cd8bab241247cc9ba880526de0d543769371186d47de00c937a92572ebc58e8041263e1b2c495901123ee0064900937926f6466e32d85ab0b4a167c2d48eb1246247cc0248045008e30ac5f38b69173a466c9bfc34104814df660a90ed17a14de600c9011037e07048079379182a4dee31a9034a6f3006424c8c250c6a012c9955201963a4c7c5d78041125647dc0df81c1240230cc9ba8bd5201e4dde24c8c18a6eb48c48f98049008a30f45f5933716d9480698f8baf00822c7449591f720221b2c9b78bab12564c7c5d78b1d008247dc90086cb202201c69b781bf0382403c00a803b189230745c180710032225c1aa8005269a05fc9b4937498930064624889706aa4ddc24c8005269a05fc9b48b9e9893444c89b862f0c660d0c62452018d9640449009370a6ef06fc0e0900f002a00ec5c3849917054dd60df81c1172a2e7c807937389322e6a9b8c019000a447c03d817f0092011c9b48b97266e2d6a9b7c01904ae48249188801100a0114023882506aa0afc002827d02fe4da49918b5aa3ef40443658b4d265e4d9459f801d261a0d5444b91f6a61b4c3403d817f008e4daa9b2d32f037e0704313900f002a2d1c00b803b16724d94986934d02fe4dae9b48b3aa6cb1f3c1aa8fcd112e2934889913716a62d4431986370cfe2d545a0871520914cbe0df81c1169247fc31a804b201e2d1c00f932ba65644da808c0f901e62d2a495cb1d175e24ac80891eb81e62cf2808d31f0dea1b2c5d785ab0b4a167c2d4901123fe47ac75891f3185547ae00c86cb009643b403d91eb17b147fe59f8b4921db012c8ff5011a63e1bd45d781bf0382403c8088b4716a22d2400f911300964caa808c1c1037e403c3659011183a30ac31a8c4ea02307040df900f0d9618c45d98c4f803244dc44b8355189701ec0258bb4925701045dc931f0dea2ebc2318c4a86e33efc2318baf07560e7c1d283a90546313448793250cae08347d18ff10a6e0d44108837104e624ac1558904989b03b40798b36989706f41d583a5038210ac32b829f01c6) (ReplayFast.packedGroup 6 0x43628afc28b22be28d29b5c39f0b3e1a8c3118790a6cb1934361535984fa4d629adc18f117504c630c831502614d6636381faa6ab006488f809d26a3001c3e6534984fe061c1969245208a07e29a2c7ff20394d0631491fea67f00e482c53398872108299ac1bf038201ac00a532f8c3600ac820d04103bd054e14b80de818f012403d40078fb21b1c0fc80c702a6001a995c4570c6e47f2991c5c703914c860329322a63f10fc99f53158012038a984c60b0cc147ce3f6932b182d47ae5fd8c3721622fa28a1cf8907e5435e08e80dea1ab2ffc2228bf8a0cf114422c8c18908b115c30890669033206442250c9a64a2442860c55b029e2e8225dc43d097540460df90c09ff348247f4d335057d22ce88688b29afb10fc4194d2587da2d5a410c281104242c2626c85104752ede12d86e3057d125624a883a91ff110c42c414b83121484819408f80822ebc59e80e901e62d7402c8b1c808301040a5808f262d052e0a5931f073e0eac0209317006209cc5db92f1167e2ebc1d28b3d177e23fc151829f00e2088458a8d2491ff00c45d58257262a2d74074828311fd2ede98f804102964c5c0188baf0c3a2edc37a8c4d1a4b2eec59e8bab23e62efa626d31f0c3a17ec0a5931f00822cfc2158b14976f010498b814b0116132248bcbb7122e10dc2268c26976f305460d84411831245e48b8c28967f18940198473082d2c569a48bb2922f10d461d414b80822c540a58baf075606fc1cf81c1043a084c1398b3f002a386c606839f075200bc5c38321061a26f20a5c041162a245c5d783ab037e0e7c0e08b3d01ee08841098273002a022c04788e7176e11240a588dc8cbb4824308865c977310f42248c14976f126460d4b3f9696095c70d414b82962d1a58ccbc907da2ec258acb1516323efa597c461225d2c6658c8040965b16ac2d2859f0b522d2412b8eb09633022c98b4b15976e01045d78b19162a245c24c932096532dbc13f8bec964f2f2c13f8b5e964319fc86b4b1f979644545eb4b15976e2ebc58c80f7074a0eac14e8b15008123fe04588fe96330e941d5829d176e01045d78b41166e03c413f8b15837e0704488808b0029245e0df81c100660052161c3ab074a245a0a5c25717a101065d783ab074a07040de814b05862ca48088b15186e010414f8be901c60a04411c117122101060a582c316522cfc612804b10462ebc8088b4b00822cb40df81c11632386c12b821f181a2c8400a804b163e00f421c8c16964330345c38b21164b4d449104b1f84ae01ec91e87cf0c363fec60b9221164d2c665d7814b00822cfc10a8b2c962b2c5498f867f175e01040a58b3f165a1bcc32286c305862ca4612804b10460eac1d28b19053a4d145f44b19a63e2ebc020814b167e2cb41d5839f21fe08541394b1582962cfc1618b29175e01048648b2c8c7f190c81a42c3858618fc411c1bf0382207c80783fa8c7f0b0c59f8823169210fc5d7814b20224c7c1cf859f206a18bc31d863f16a235f45aa4823975e01040a58b3f165a12644118b150586305421f931f14321bcc7f44b15975e1bbc6114823858600645d7814b2022010459f8b2d263e0eac0df839f0382403c13990ff1046286436e84ab17b230ac0258bb8904743fc0e081bf201e404430e85ab0b4a167c2d48b191d6230ac12b8ff9162a208c33c933b1ff6104c8dd85051a492c660e081bf201e10fc58a825718992c5633a8a7c858706fc0e08b1509322c948078b1f002a00f458c839f075607641398b15175e095c01180f7167e01040a58b2d074a07040de812b21aa2cbc36e890705864d6c08b50d5873e0eac0ec8273175e4c7c020814b167e43fc5964b17873e167c58b8236a1934d5c99d4ff9838206f436e9327057e43245b44fe990663072692c6191859313641990ff17b12cb65a78b2d186a30a4808804b087e00640df81c10932306c8078bd7177348f42fa9034967f010459f8bba97131ca438e4b81970230642258c329703113c22a8c16967f19ec7f94b359812064c60c4b239712064c5c042c39632087c59192211002209416183ed16692cc603d904521612c9e01e8b8696432e1c0c68c0c8a7f012429f90b096371ca43c8414b8082052c5dd41a9837e00ec18c81a9027929d65a08bef17ce2ccc5b0414b873e0eac0a58273037e07040f28014922f0a7c99143fb8032007c5a3414b975e2c6c8f5814b263e2c8458d867b175e0eac1d28917053e0a8c10a91c9103e087c1fd8b31164e2eac59e8bc904ae0fb453a4b31976610e45da43fb873e0e941fd4917922e0e7c1d2905c922f4c8c98f86fd175e044c481c9171212240c157892e92130aac1598908922f23fc48b82b912192cae31d9034964f2d146058c09179e012c30d923c964318742cf85a908e2494c209935726a92c6e5d7814b263e2c5459783ab074a2c6c10a829f04561bf410a8b2105022c8c1cf83a5166a0ff436d83ed153d2c6e5978b1b0dfa2c7c12b821f16460e7c1d28b3507fa1b6c99c4b1b963e095c59783ab074a2c8414f828113752c5e3bb8790925724ac2218439183124ae60a844f184d207e00e8019167d1efe2188439202a30a229bc03b2611052e020814b17750d0e28e812e8297191498f867f0dea16941d28b31073e167c3b4879080834c7c1d581bf073e07040208343029614dc80782732401)) (q (ReplayFast.packedGroup 6 0x2dc08187db84e2386a001cbbd037e070400b8003003a2cc459e87db15a62d4e0318014967b16ac2d2859f0b5207044198eb0966307044198bd895a707044198b5e914b01b45de81c123ae0dc600b8ad2840f040c7df41a980da2ef40e081a9009218dc1038bf9180222945b18371206a2b4e00e8bcd106709c405b43718092002400b931c840f06a45df8637009240e20d4c06d177a07045f08be717de1b5c8768bcb04e200dc05b406d977a01040478009008606a4036806300c2081c1b88ad316622f845a08be7172e2fbc00c8635106601ec5f487cd06aa408444b911926aa4d845f54b31808201b40318207177a06a41b88ad300c2010c0478637166200645a18b4916762d545a88c13208e18345a2876d16a52cc631b80410086023c03d87cd0d8e44fc5988281206a2fe2598c637011e40d46154ad38082010c0478bff169e2fb4621801916610dc6020800906e22b4c9c18c2895a711145eb4207835201040048bbd15a6081c1b8938117ae30a2103c06d040e2ef433f804100c2018c0d48043011e301459e8b4917ce2e7400c807b0f9a1b1c89f90a504fa4d946174b3d811e010402181a900da018c0308bbd0cfe081c60291f7167930166148b4f17da2e8c00c864310f601ec62387cd26b24d92569c207177a19fc020806d00c2018c0d48ad321aa30146148bed174621ec9b28c46980b06a40368ad3008201840218009011e3014408835510ba01ec00083fb0032006c0bf8b4916762ce4808863522322d32602c1a900da081c56990d5177a19fc020806100c64d946028be7173a42946174c05808201b40308063008600240478b55188a006403d87cd204230143768be9173e21ec61c4c059732428c60250d58082018c021827d01a243546148be721ae44fa86ac0410086023c86a8b4f17da006432191caa1ab0104021808f21aa435c89f8be10dda23b286bc0410086023c408835500f6006459e50d596962fa400c931b227d2b4e98f8c35088a3092103cbbd0cfe0104036806100c606a40218009011e1b2c37a90d521ae081c569827d270a023c0208043035201b403180610d96081c8a08b4f16822d5431a913f0e2a1b1c5a9888f230545060208043011e006403d87cd0d8e0104036806300862eec89f8baca1af0104036806300de2ef43038627047543565de86f50d9619346228c2916922f9c5ce8c25185e006422b931b214931165de8b55003231149c18bed174621ec6234c45888a480a5aacb4f16762d045aa844510f52b4e0368bbd0dea01bc0de90d6840f30a45a48c250032115c901406d83520104021808f177a081c0368c2917f22da45a4809d17ae447c3e683550d8e1f6444b911517ce032413e82831856194486c86f515a5301e0a385a5074a1ea2569cbf915a630925ebc43108a2214460a406d8082010c047806d088a18d48fd8635088a2cdc85c8c0680db01040218009011e2ef45ff8b4f16de00649c1807b0f9a1b1c0368ba300ce2fb4599c643110901b65de8bff16de2d3c020800927062ccc621867f011e010c00c807b0f9a40841038627035201bc0a490a300da311c328904917ae09f43a786c897af2ef400493830086006403d87cd0fb24502103c1a90082010c0478bbd103e0dc403d87cf1ff6081c6148bf9165a1ab45e94207811e207c5de81a906e24dec020806f0476081c033808f0086207c5de81a906e201ec3e690210f9e3fec5ff8bd7169e2dbc5d19249247a2ccc8518c1b0c32310c623917118890dc68268041001243541b89385888a4e0e9c0843f18690dc66148b4908ae11446128c1524020dc29c0c445088610e461d936118354de65af90e317b1475e86a8bf917fe3004318903483530104037806b035208ea8e6c45b222d45965ff845117ed2dce31e90b103f60a2c5b141a9874a010403283ab00d60a740348043011e01bc5de823f16e6419c9a881a918022fdc5f08b6317fe2d0c22891cc835306a48eb8b7116de2d848b28b66a3af301c3e683550d8e225c9aa888723ae310a9aacbed17de444c5f2535188b62142833c67f0c9e300e37a86c2835310c442883fb18064d44228906717ca2e6c0d48887170620441aa934ca6a3300c1fd8b4f17462fb45948c1b013a113c9a84c0396de11445b34b7380de0104035823f074a01941d5829d00d2010c004808f022e300c5b9935516de115c5b55355886201bc5de935508ae1fb422c8b9f16962fa49518c330032027413f8507000e2e1c3e6934ca6ab2d3c5d18bed165230d400c809d08aa4d460038c3b0f9a06a49a68b8a96e70194034806b00862dcc5a78ba316de2fb4594935496e7010c035806900ca42ac5b990c8a1572dac5cf8b4b17d2301c00c809d04fe4d425b9cbbd0cfe189c327860700ca01a403580430dda42ac5b08b5b166e18dc00c807b0f9a0d543638897214a19845ba860d0e2a2dca855c06b180e1f3436391151759301e88f8b3c98070104032806b00d22ef45f08b6317fe2d0c5cc8bfb0c6e006422b91cf223e30043e683550cfe193c3638897093242945fb8c052156300c30686610dd2301a9b8cbe904fe2daa53aca7517c140261b7838502ed2e5637b937090b718945ea84590b5606fc2d2859f0b52070401e9335002a3ac40338635172a0624290911910b63fac804841aa6ef00f480853758ef21e429b8c651052a) (q (ReplayFast.packedGroup 6 0xdc4001806d177a199c05481b9040e02a45de841d266a4cdc01c8035006e2d9c60b8bf717062f4402280ed261a01ec0c787cf243e3fec5988c1e837301b400183710cce02a40dc9335007200d401b8bf7183a1b5c56980e501da3efc5b341b980da000c1b8866701522ef40df81c10372403c1428e1b186e2fec5f4861110b506e65fb8be50c6601245fb8b6701da06e403d42858c4a479a0dccbf7264a2292054cbbd015206e40e08009008601ac03280b720b2221c13880e5239a2f4403d8b1317ca0a145b3466786e2000c0368bbd07560e940e084070cce2c8c004804300ca0a74443906720b202dc072825304e201ec9978bcd164e2292443cbfb110e2fa2103c20717d201245ac420787560e94833820705392d665af863716b24c74443cb6b01da4c6c4434b59977a0eac1d28b5896bf2ef41d583a517c22fec024863716b3419c98e829c9647199c036806f262e00dc11d4b1181da01ea452c7cd06aa1b1c44b913f26a9216e02488b68c6701bc05d8fbf0c66039408186310dae2fa402491f28ccf0dc4001806d00d64cd401a88a501ca2ebc07686671f7e2d62333cb2301ca4cd401b865700d6183c076863310b618c436b8891112e1f8c7fd835509d22c4403e8fbf0ccd2c8e99a8037006a01ac99b8b1f16462fec59ec0ed16d52c8e072934f016a094c591804501da213c5fe4b2396be3f245b64b1f96fe03b45ac48a580da000c99a8037006a01ac3078371177a2c7c4528b7f16f62e1c8898b8d0cfe4cdc37a8b59008a4cbc129936a914b000c99a806d006a00dc3078b1f00d60dc403788a50f9e1f347e68ffb0d8e1f9c2078a4d10962c8c99b8b3d1c361ab41299218967b2ef49a78bd5187e2cc6356862304a64bc2591c06b266a00dc3078b11006a01bc1d583a516460a8c7e8824106ea0d045988bfb17fa118c4ab4b318cae199c0358407222630c461b8c4f08c614747d14b23817618cc889820717f5229699a8035006e183c58f865700d601ec0008045031e199c99b885b8c66444c5d74667808a2e9c5b546338b5616942cf85a91ffa081c61b4371800601b41b88667001200e401a803710b622945d786ed0c664cdc569860f0cca2c7e00481bd1122225c7e68ffb06aa103c03d8001008e05fc5888b7726664da45914b11963e4cc2569c1bd17a22e0c3088c1d0c62198444888971ff60d5480e8001269a30240bf9333173518ce37680090072229401b8035177a2c445e88b8316ce1844022807b0f9e0d547fd889703c2198418a86330c62307c6108ad318392c463768009114a00dc01a84a700de2ef4598811b016a094c59e87cf06aa3fec44b86ad222644dc5bd8633149a2c4259ec07b008a2d72598c1bd10a63f343eb889100f6000489b8045008e05fc3198b5b16ea0d2c84d4b1f825a0782588cbd917ba2f6c569c67f0e2a188c82448a5837a039407c80ef20ae2d8a42dc6670012216c07280f901de3f6242dc06d0cce00d400483710006216c03d80010092011c0bf8b7d172e4da40c78bea90b701b43338037006a00e41b8800301520d5444b885b15a601244524ad386aa225c3e78fcd177a2f845f2935516fa1bb433f864f149a44dc5f886330c462fcc38a8606914b18443e78ffb03c21ab41d98355112e1f3436381b9245e4cac89f8b110daa090c142839690b72f445e68bcb0c1e1bb431b86608ccf000c99a806d00de2ef40e08423816e09c411d4371800601b45de81c1002e00741b8933501f21bb405b825304e22f2c333903d15a609f499041a997a22e0c313827103ea0c6411f400380da01bc5de80030352108c00b801f003a006c59e885b094e070405b827117a22dec312913b0836141c243485b977a070459880b704e2386c5e88b7b0c4a106c9b0850f17aa216c5ed8b1f206e2232211c1c10846229407280b0914b2294211937b177a07046129059020602dc5b4825304e201145e9807b0ffe1ab2452c42301f222943e78c4a914b03e45de85ab0b4a167c2d481c11ff602dc12982710d5a4dec7584423977a19fc21188a4973b03e437690ec884700dc01a800904a602bc2118ffb0d5a2eaa211cb9d037e06f43e7885700f601f4076817f176a18d4211851d1f7e05d45ac818116b52e760e081bd009601240228be716d20a6c06c48a5806e00d401c81bd016a039445287cf00f600040258049008e05fc60a8b8517a62f9c5ce860f24864ccc60548a5977a3fec4528b8326fa2f44365861103c21a8c18a8623183d22967e6860f26f62e145e99243149a212c6058c2d0ef2309a0d4cbbd03822fe402581a906e201ec3e783551ff6225c45280b726ce41fa452cbbd04a609c43568bcc86e307041b841a98096070407281a9002e02c20d4c0e5038202c407288a4800701b400180e503522fe40259059002e229631a8037179a02d41298bd6835303942d585a50b3e16a407681a9114a3ff482c80091f7d2f5e35690230841229631a86d7114a416405a8017007200dc1298bd10c224c42452c6350096417c88941a99856416499f80b5002e00dc60a825317a6444c44586ac800701b40df81bd03522294001937b185618c436b8bd72226183c44888971f9a0d54207807b00021394021804702fe2e740b98341181606348628b8497af2ef40df81c1182a00e400a8b3d008647f25aac253016d2cc60e08ad30162) (ReplayFast.packedGroup 6 0xb0c992806900e216941d4806d040e2f945cb8bef089e2fac3b7877b0f5a0d5c5f98bf517c60cbc3cc8a9a840f000c5d78071002e4cd40dc808f008201a40328bbd074a0eac14e82c300da081c3248431050a4c9402185a50b520d9c1fd87710a92109a1fdc3fb089e307459a853e87f72e849a48c0e86cf023c037839f074a1dec1fe811316322432142cb6716c22dc45ad844f0a7e061c5b6877b16c906e600b80710862000c14281b900863fca142c0e520b106e600b81bf038206e4032801483732ef400b933500060eac1d2829d058601c42188bbd2276005c99a8003175e01bc0e080b704a609c411b877b1766113c5f58c3d104230f436d8c4080e32ebc00b8bbd00060eac0df83a5038206e437e806d040e01c499a846523920a748339325154a00540218069050a416405b80e504a609c438a4285a64a023c03d87cf0f9a1b1c3ec828516e61b6c5fa42858b5616942cf85a916a22fbc7fe87bd174906e60dc807180e22ed20dcc017038206fc00a81b900062ef48738017266a2ebc1d583a50382010c032829d058620cc14242c38c92437a142c28506ce0b0c60b91eb003e4c6a1b3c1c117b230745aa932e8587070436e8b5510422f2c9978be483732ebc00b8bbd000601bc1d583a50082023c0dc933500ca0b0c14e8117209a43fc86441b9975e01c4020808f00862ef4001861d00de2d2400c807b0f9a1b1c1b3806317ce42c40dc8c2a86cf023c1d583a516d2045c0d48c2b0546462a161c017175e01c4020808f0586010c5de80030c3a4cd4034806521ca0fec115836716822cec59b934916890d9e1b3849917c90d9e2b4836726e515a624c8c0886cf4d2424c8b668587010c612933500d201948554071975e005c00181bf00e2006400d82c3011e0fec40f8b39219a08ac5a68b45032600043e9900b0ad205141818d2506cd15a600182c300e2006400d8b3907f643345a6808f103e08ac5a2819300021f4c7f58bbd002e081c5a584e50ad2175c5ab42c380e200745d58bbd002e07044194207803a007c0e0806d07f620cc5e840718096005c0018bbd0382081c03882c300da416408180b701ca094c138807b0f9a40849bc932f16ce438c60e42c380e2081c5d7801700061efc10a87d5050a012c03d81c116aa0b0a3eac1bf03822d4a3dfc3ab074a06f414f86410f7e48b406f47bf8c8240d4142c0f9167901c60018645177a1bcc33f82070096005c30e83ab074a01c482c80e500f61f3436386c304fa48fc142904905391c565d9932f17550a1614d8bac80e31914379867f00e1081e5de80030352012c047807b0f9a40843638baf0006081c14290350bea18ec5a8923d042a4de2103c08f0082018c10346418c76190c5f74285883a29d4992923e840f18fc81a863b17dd06e633f86f30c8a181c038c6bf0b4a0e94719406d88e2445a00bcbaf0012010401b80350072005c001806d037201c41038285043e190402587150f7e06343ea807d0cce1f3481093788fab30745b380ed23891efe0048041006a005c5c68b1f16551c566088b650d8318ec9084667884606343ea88048c8330545c28bd316d2302c30d80ed24850b0e3e787cd1ff6408421085f50c76077c5ec4285800601b403882070012005c7df80e5176a2cac5df42078012010401c9357125501c600181b90c962ef43798070837306e40368bbd000606a4004804100722f945f38439002e2fbc161863b24222d820dcc009008207dc01b800300de2c5a0d4c6f30c8a01c633f839f0b3e301c35f406d80120104001806f00da07dc0d490d10092192401b80350072005c0048bbd0c3a2e0403881b916f62e1c07c807b265e1f3412986c7216243fc5c641b980722e040248037002e2ef410387cf0f9a3f3436390b1050a03e40dc8e1517aa30f4997825321fd06e601b8bbd0bea186c0fd8bd904fa06e2142ce1b23c230ca103c07b223603e461941b9873e167c33f86f3180e1b02038cb8100922ef45c18bd1182e306403880f9223614fc90f87cd183a307c363867f0c0e1c546108641110a4c745b3406d800600247fa8bad00da000c0048041006e00d401c81b9050a03e410f8206850b000c0048041006e01b45d681b90072005c142821f0cce063c00087cf0fa63f347fd900b0f7e30248f08bce8f7f00240208039006a00dc10385a90b3e144c3df8bd109d20e7c2d283a50b3e0ff42f48bdf07da175c57547bf861a108c90a8c228ccf30645ea8c0f0c67186c92144238c3646e21b8c8e1025a2322142c009008200d45bc4207982e2e1c70d8c0d235230ca0dcc00921a106a60048041006e06fc2d285a9037a406411b838d0ee20ddc3bd81730a9102a63fe87e702b501c60c781a9183101b60049109000701bc5de806d000610c489d916500e2111422887ed182a02a400480371fb906a60bf818126dd02a65de81c1266a416405b8be50206094c138863716ce2f44442801d1f321ab2038c00300da2ef4218913b22ca01bc0e08c1b087230a40389335084501c62278c3b089630d421c8c29003e10c41d583a5001200d405487bf1716310c0388b6f054601140d480770a7e1f345f687e70cae3e8c7e88ff10a3a0cac84e8ba2835305fc0c09369174502a607280ed1f7e2dba001cbbb00da01bc5de81c100060dc40548017003e007400d9335035202dc14287da8153))))) (q (q (q (ReplayFast.packedGroup 6 0xbdc090832097fb0bdc1914bfb8ba602e43ea81d31f1e1a943a1814901763e922c9c5930f3d2fe61de927097ef1c2c33c84c68f3b1a7c3d64287850e1e725fac73b02760c9a5f9c58717d52fc63ac90910f212fbe39c81eb064d169605c86b10b492fb60f48326851b07dc05d828c97d719ec3c34be98cee1c325f3c92b17cb3e140e34be3925649340e34be18cee1c1a094c13b05ee04a25efd2c91fce4c8a5cfc24d075907c61dd81f10e720c8a3fbc5c7173d0e560b1914a866b3ed43fb412982ba04a2143c395050e0cd25eec3d103912f6e0df82f71f512f3606b8bcc97b307bc82d4bd78ba63a1a5eacf8907e92f4e7ef806322ed2f462fd90f2971b1f543ac8b8c979f0e9c1ce8322979b035400a4bcb83a63ec40bc4bbd85ea2ef25dfc5870f0d0be617c871c977b07fc1a74bbb8cf61e0a5dcc2f90e56201a5dac1e3064d03863ab80e097670b1413a4bad85ee00525d3c57f0f0d2e165c28009006610bc2434ba59fc2342c72080eb1ae12e8e07a8d0a97430be41d64b9f818207225cdc1d31f1e018406e4b999f120fba5cbc03908352e362e983e90faa074c7c7875700c23f025c5c01302f12e1e2658e8a970b12248a2848097070bb47274b818faa4d9405c4b7f8d7a181a5bec6b905961c1a5bdc3e107592dde0ab85c5038d2dd609d851696e707ac1204b7185a21acc3834b6f85ea2d025b6c7530eba181a147c28f103a21025b5c3bb059607c412482748d671acc35b860682b3014c0ac40fb87a203ea5b4c3d325852d9e013921e96cb18a490b47eb8f121faa3ecc7b10fb104be21b812e80e310f40384b6380924d2225dc0f10975163e31b93088923163c2484b6180924d725afc44326bd2d76011933c909f11344274b5b887a478a5acc63523812d5e2248eae96ab10dc8374b538092411a5a8c3d3254d1f9e2de87e68a9301ac2a440878c32021a484c2b112112d2e025933896930ee496841c58b8a07125a2c01b2699001600c800496830eec9454b3d88b2467259dc027244100a601490a8967300e485d478b809e432a389c78b0e25203e0c1880e949b0b14526492b8b8e24aa487c3cf121d1f162c087c48f5b0ef43d64b3780c647b259ac10902a52cc602b923e965b01a49b44b2987724b1a593c44f21a52c8e327920a963f06747ed4b1980b641ca58bc5b725312c5601e9166962701a48f8467d8da218ec141867d0d5d0e46313839086af18a41ab4aeb87724b52569c47922c12a960358fa294eb00fc83e4a4d87ce1af41018fbc926f16cc25785de92570f543cf491782761d04192491583fe41d2487c5c324c923e62e5908e91770ec415b83ee8d271a4434948a58b8e3e1c7c181c7065e1e7a450c7b30b7e1772443c8870c0e0be47d4488784061adc7de4885829a178a42dc6b90171101620281c6906717140a781c690470b7c200481f8bba1fb63e0879e8fcf15447d747db87be492a3ecc3c90d520acc45047d58ba60fa43d447c58b3216843dfc73b25351ef60b283e106991eb639a878e8ee30ee41ed92d08e2b1d5c3c0464180c641922ebc3e70d721e9a2d5c75521c116961f485d301721ea435a90e08ad30fa48a94391806e09c40fa433b8c464db2097c01f0c1e22ec31a860f20fe007c448888f1f9a40842078555025d0ce619d83910671152632b842f0ba214fe83b81d2884b007430888ba87f7012489f43679f9a3fec42a4357807a4632161c479220d0a16015861b081d06a602d8121033605e2047c67f0c9e1afa043c31503c1020e31291fe80e3015c8f14017865a42fa001c003163a005c1b38083262d005e1b3801720b2010200bc08700e22ef41d585a5074a16a41428041011e017c02e805900b60a742a3801703520d5c5ff8bf917322ff41618521126d0d5e03882850082023c1d2805d0756016414e81a9002e017c2d285a900b6151c5de81bd16520b0c1ab808511f10d5e5cb827f16b50b0e48b8b3f058610f42298c268353017c2d285a900b6151c0de890f122a23cc04290c11195005e1428041177a06a41ab83a500ba0eac02c829d00be2fe45f08641002d0d5e0208059074a01741d5829d011e4322142c36720b106e630d802b06ad01c603881b900be0d9c98b4207813206ac11c41b980062c741b3931703720d9c1fd8285177a0e7c1d4805d00b2081c29f8be7184a2da488a827f0dda03c44068425104a2ee415f8625214e40b489d8253165a141c0fa8229064914fe02c8b5d050a0fec0dc820700ba016c0218367038214fc21280830162023a29fcbbd086e10f460b8be9173e1894816913b222a141c5a5880b22b62e1a212c0831265081e1d2805d0756016414e81bd17f22fec5b1843d1546292c04192cc83730d9c1429357177a0eac1d28b3f0372081c020805d00b20a7429f8425175d14fe02c8b5c884b017458a8bad04fe020c48743fba6ae2eea1b3c009005a01021abca4d062a1f12142c003163a0a14043804085874dc45fd4285805a025482c41b9821a4162038c003163901b6015861b03bd005e5fc8057180206f402c805b16c62dcc5cc828b102228d442e8085084a053c4bc4003977a000c00b807103724d5c495806d2675081e0729059011d06e65d78017000601bc5de83ab074a4cd40dc8041011e019414e82c3264a208c00b9335037201040328baf177a000c1d283ab053a) (ReplayFast.packedGroup 6 0x297e2df85c10b7a297a916c6290835475e06091d69ae70f1c4194bdd81822f726b8c069085931868f685de926b35c46b98c6101e6338a46ac8d51269488665184371949487e78184391e1932c678d8cb0a3e316fc7184cb1996247c466852198bf610b290bc3bd0f2928ae51588c28fdb1fb42ef520ba51e21f28ffc2ad14f5299e15882b714cd47f61d08399064547ee2c58e2b071d02ce009800d016547de091813e97b30eec13a8bd904f147ce2c38486a0a70f243f54f2d876a414a051c0a307592dee0de8b7a926b24d44684f1b9e363cb421c8f4aa3e310dc65f4f1b888a114478d48d58ac6157446a44df80962d520b0c4df02c1479e8f389c1056226ea8f3c2b7055a274a7b0c8510826226c31483269163188420c433d879e22c419e481f8b7e207a5d1d1e717450bde34d841a82c30bdc0b04f43878e0fd2281c50324cd33267a18f61088a33225cbc625172d35ce07680e918a503ae6b98e5501d634328f5d1eb23e2344c0738c88a3e303ac0778c52a3db1fc40e351eb9af2338c07a8c6091e7170497a81c6802f014c00b48f191e223ca8f3d1e71a2603cc64451e781ee03e46294ba39c822e8c6404a31975a0eb2516c28304fe38d2515c83f0bbd23ce5168a31055a23da478c8f314560ac447848f385560adc47951e38b820f1c2ef87f10391478604f802d0165475e1e8932ca38318f43f44dfb8b820f1c97b4dbd9bf6326c0c08dbc926b157c49a497185620adc4b84b8b801e2e2a5efcf831f0e092416483df17bd46361bc80910cda46328dcc0110012051240bd2b9102e2d428cec09125d941ce2dc907290470f741db8822a2ef06f48bb81d69faf16047eb81b682d305a41048352a3331874311877ea31b081411f4667803e199a3ffc07d0ffe077a8a7c37703fe453c3ed518b80c205d28c1c62703e945de82683ac81b303646224bef87062fba38dd0e30e3541361a3904c90870f0c4214d719a1632040738d709d5f002c75740db8016002406d40d98026004406c51718d42459e398878ea09b049438dc71b06013ff617783cd1ff9057e0af904c9f2f3e5c48745c3879e170a8b2c3b724dd42b62e890ac97c70f7c5f14915877241f22c9c2fb12290a1e7c187890b260a1a8b0c3af07e9456e59f823aa2a7326c64e8441192d452e3a8875b255d451625680fc8f73090c1d987b8a16b180c85a491586ee24528a0c5751f892f9e1ef81ff07aa171c48a8be7069d44fe1c483fe96370efc58d513786b62e62884c3bf0759049e09385ac90870d6c42151018da63912879c1e70471439e1c68677047d43962658d78a1c7004c00880dca1831d5c86050e186ba0cda86bc3b705b2440286ac2fd069d303616281ff07be3032869c587098d3ef616281ff07be3ef2270c4e10e393eb61e48faca1a3004c058505d8d4a1e6a3d1c2c520b9170e2e187a2a197102427b4a1f825a287a0f2c1e5011a0902864c5790ebe1e12862c02d01613ee61ed8fb8a1770b641ed90baa07b054481e50c18ada42b285dc3b7080142ae0a78196a1530ddc1a750a38996344a823c239208e08fa807c733201d427605c829722f1426e1dc92baa11f1cc43c6507d8b7249b2839c7330f1930f61f08c3ca0df0b9c7e750618cf608fa82fd05f0fb517ce17385f2a0bf0e9c48a505985ce493a826c2fb1229411e01892e8982b076460a877ea07b0f3c3a59061121d40e617d83ac85230a448a74be39f0e3e0c5f183a717bd40de3a187849087210c43a5023806206ca421c84307dd1cde39b8786a0330f0c1f94bdf87aa2f7a808c02f02792dde1e68b76a01f16043c04ffd82ae171419b9297038d0b5616a90529fcf0f943914fe187b21c8a7efc3d90e4f0b547e74723877a4b022fbc7270bee1c8a7eec3d916913f6e1d8826296ff1aec5bf4c99994232643748c9c9fb3002409f4fc9864a00ec1914fc1805e08da7dfc00f001202ca7dac5c707aa071a7d8c3bd0e8216e43ca48a587aa22927d7c3d526453ea62c384889f4b0f0c1f74fa38d4a02ec1504f8984060a823d1c74b0f453e160b7816d00293ac6033829c86630f3c2e3892b0662071a757c00901b938ce1d883f49c4b1fd43a3819689e71c7c09584f2980f0f846034be38b8e0f547c38f8317c50f8e1f192be96f70bd45bd4c2d8b8a15546164e15841e0c8a692c8c30f45313e11c824100ba0832625c02f027d311e1e483f497db04dc5f64c4580c205ca143c3cb1f06209c143883684c3090c1304c438ada3e32620c3dd259530fe2c386750f0d30f62e8817103ad30ee0fb8236987319dc3874c378c46187c3824c3589a610162e28404976709245d94c3380b2017414e4c3182d24ac239fc3bb0e7e1a843c74be78e8605245f34c2f89ba1d4439582f8985b134c2024be587aa171c5f292c8985715e42a54c29886e32f2606c3d51819309e0e980611f1d30967128d7105163922611c2811d4530860168098983f1fe4461892a983b17141ea890f02ae2f923fbc3d10fed306e18b83ac97ff2ffc60cc05b02f13036124829d1f7a02ec3528c0d26450dee1ec82d906f5305e7758ee70d9a3ba260ac2410472304602e9064981f01748cc47f78d521fdc606cf852591302e102834e96d71d643ea469d8d3a2daa604c5551f5d301e3af817106a130162e38e4a98030f0c1af83f297a7174c1f48bd297ff)) (q (ReplayFast.packedGroup 6 0x485e1f68e3ea3f339441f68e3ca3973b642268ec6a387096403651b5853603728bec3e525f945be74684371cc545a621b8ecaa21b0edc95550719d9610e476b4f1b9e36110c22c844f1e39410621a844119653e662268cc09b6b398c7398439191531862e083cd18c1358e1f28f8e9abf095c3044c2988a230a26aec2f507764aa26aac3b526451ffe30a87fe9aa719fc34182a29a9b17ec30086a281cf039c03b4d4b808a03bc22b807a9a7f011c69f4d498d8e40848b481fc9a8b012c00e90409a8318443304d3f803a061c03e4d3d8b9a17b2275c741242d13a62748deb0a4639f2274c5210a3e37d2273c4e91b52139c6da44e989d613a47354d018c2a340269dc5810a2d2d4e3088b589153190c21f80f916a5159e2db85668bef22a42fb4ceb8c6e03e43768cea9a6f012481d4d3384fa0fea698c28107f534be0798049239534b68b7902a90e7062c4394d2b865614740d44d29911e408431a8b4a9a4f012c00d818d00f9348e0068009068205e2690caf50d522bca686c047030e2d1a18fc31f07213416307845121b933ae330910d018d33a6371858e99cb00dc1348c53820241a2457c8af05d92d3e00c80f500f52d1e22891f894fb42cc99048c78c164d4a449c5390fbd1ede23591b48c13190c3c58f9900d9159e1dc8790834b1be40d284c31a9106962b384c3016a314c26180b5168e1be437a86fb097a1b2c2ea913d14fa182402c8b4f19ca1edc6b18d531a62352c3078ce903491ede05a8ce500b22d3c30587b71aaa34cc6a6863500ae40ec330827d1122223c06e8fcd2042002c04c889319d2357a449c029223233f40cd8d048f6f182c05a8ce500b22d3c2ea8ceb1a12069602c80b50c6e1984448888f11263f3446387b71a1a35146a8802919ea00bc0d280989a1b408431b805921d6002c04c81a11a2a446467f47b7816a34341f687b699d7182c05a8ce519d63444674c0590c6a198444790eb001633a2675c059016a348c690803119d3161404c4ce580b22d3c6728ce91a5a10dc6954ce999d233ac6884d03806208e2675c6370c1610dc4098cea9a0309640ef4ceb8c6e0164598827d01ba002c04c91bf0356340c8788d4099d333a421b84411a8d33a66a2844d1aa12d3e4288033082e10545a780990c5216d411c81a5251e1452672cd53086e11046a58b4f1ab9182653e84bd227a130c05a8b470dea1b2c6758ce51a0200cc20b8ce90c12354c698863519cd340668884371a1d33a6305913d19d234b431b8ce699d318d421b84411a1e34046978ce790264452672cce7086e11046728ce91a0300cc2bd841499d7130c05a84bd0d9634043088d23168634a46754d239a5234c2680c4bd0d9634046988ceb1a4e2d0c428860f1a953406365860b1a0234b46738b43809e2d0a680cce30c161b2c0288d09168709fc81d4a7d897a44f426180b5168e1be437a86cb1686084c6808d231a0e18d405a86110cc2223c8108a7d04b233ac69ac0512249348e1098d531a4634a612c8a7c9a0334042a78441089a34a46a24d019a2210dc6808d471a5300cc20b8629043a1e1a680cd010066343a680c05d013215f420a8d0e969f00cc04c857d08292d1e37d8d0a9687017491c829b01be49dc8e14567898602d437c86f50df612f43659071168e34f46948d3f0ace111422884591a6e34d469d864f202a109c2b580090829159e5a185d50b1e22547f58b4f1a6e193c80a8427001e01a428e88711a022d3469d81890acd2d3e8be858e968f41c426180b50df21bd425e86cb168e012c5a7932b12663464684860b20760ab453e532b89861be46a4c0b51a2d2d3e2228d16968f130c05a86f9097a4cac688864f202a109c00780090b9221c45a38b4f169a356c22793311a912d362f3852e968f114422c8b4d0bce15ac20a8b470a5d2d362e48d47169a4cc620a84170a1a18a47c6532b898602d425e893301da34448978ce2a0e3130c05a84bd215e41c4688532586ee48e2838c4c30dea1be405a86cb1a2e111431a804b1a32182c838453f868214fa956c7b325594c8e1bf82d4a643183c21b907ea07718dc81d531f8ff2349298ec7b3114238ac80c47eb8d521faa98dc3c70b8238c2938c3bd0b6e49c2986c3dd0f514bb60a68e4b06ba38923ffc2590ffd4b5696a92ed198d4c2608384c8a5ef096454252f5807a105a976cf25089e3d4296ad2d519ae10e479a52d5886a110c65d52d18d8e433a966c0590131444600c9110a597007403d52c7808e01f2455c64311554b0e857829c945728ac95652bf82a221d295dcc95086a325a95cc5c10f5e177c3e0892aa563172494445eb8b6a17ac28852a7896212a449c529b879e1fb62df87ec9fb300447ec52978b6a1444947c5a10bd94a2e0a683cd11e53e362da856b1f194a161c58c3ea07b0bbc81e526d857238ca90bc2f506da4a123e4c735242d1bc637887c91105499e15c83f0a4cb0f9c3d3524d8c92109a8b8c3d3103d2fce1c68bf28977014425d4b5f803a2d7a5f6c3bf22e1057e1ba815e89c30e045f64087804e021a17fc2ff09c12c8e0348b22a4970eac001868d073e09e285cc0572171202602b8808a2db01848b651df8056477a003c04d000d150e0348542a4870f3c54a520b8b7e482c2ee523f8a7235c254dc3c9078a0f0c54d4bf5870a2fd2917c00f001202da0b0c13302c1) (q (ReplayFast.packedGroup 6 0x3ea9c6c7af27194fee1bc93fa988716e4621514d8ad64532275c3bd09d534d621e8d34a81b119c89e4bfb87962fea5e5cc271795221e34e8886850f0f2c1434843875e210a91ec02324791efe2c087be922f0e1448b50c985ce10023b0c3792191173e2e787610f514f961dc83dd27ca2622a05c3c7274550261ee92e09c57136c2894d6f9c56177207bc0f71ff1346668c9318984b3ebc14192c8945b28b46128d81050235ba852c05321623a8c8528e96a26f0f1c89b8b76a50716fc94151f187921ecc8f8540789c6495aa02c4f90a65345668a8d0f089a345a3f5c4b90fd50cd65ee80c10669385e3b9876b064d2ef61b58bbc9a3321047c38f831f45341e70b8d1904b7096c68382591a15500e2e08e4aa8030aac1f74fa39f5e3e8c96453ff8abe4f125eec5c117b94b1e2c18bea9b6b4b1c6da53e3871a4f8a9bdc4bd26f54ff63a590e097770ddc5dd53fb82d6146a621c733188530b62c18c2ca183173c8604e1d856e342a1b1c30d203a06441b1418b98ea062c6454e1784b6387412b8e4684b7097c12d8e16a7f31da41a7434d87320d32870c2ef21c14fde3aa874f260a41ca7fec35b1ff94fd634a93f50f5616642d18793073a1a2a9fac39907461e4c9f9c59d0d1546be3a091aea7e302ac4e65297933612e44694e01895e266a6dfcdbf18fa38040c68d9c9b7f4a5c63781871b7d4a5e0c18181194d450e25c8a54995b410465644818c0e4f3432284808163003c00480b097eb450c0e34b7596ea21445fa50e98b6a1ccc3c690e924a64a5a5eac3c705622f545ee53ef87ca442a9f6c5b309624c6a9f5c14f0ab223ca9f4c3e501a6073a9d8c3e527614f9e1559026a7cb35fc3d447638b7a4f123b0c7630ec2181a9eecc19001a46fa9d5c7b327314e6e3d993dc8d5f09243574fb784924e6c16486af853a3edc9d58272819303243574ba98a2a2ea428853b18b9a442c7c881d29f1b16dc2e485e920e61ccc7c693b1251200f48e64e259c4a071a9f1c091036d4f861de8790a7bf172c2db87a91afe1eaa9eec3c9103d30b625f85f084df053c616426784ce09bc1d64965861a25929edc7910b3216ac3d452278c1e01249138b46a36b018c8da53d9813e00d47c851e9889e47a29ebc05901fe43e29eac3bf16362fb43c993d38d32181a6bfc64d1afd23e63ac88f8a347013c858472d8e5a0cea3f1c0270cc21f8c448812d23452c460228b10930706044c153d180ca10a29e7d115208a49129e6c67f0c9e181a9e5ce891b0603bc64853c9a0fa41cc1cd8399100e1e9c9e3c6b526094f162d885dca29b17248a650e9a4c215ec87451ed8b8247b42ed47218c2e01b40f087210d2541a60819068a78718a43ca53c18d024efe050848ea48310fc92051b38c6e0124308801d277e07f49e0807d06ba46cc91153c18c2220c29dfc6370c2244d2629c26d18a515062158601091d13f621584290c02150420b90070016123c27e5233809248cc96553bd8b9e1d5c3d2514780be451a81ac0ef20694eee37680f924094ee63748664a58f4b1c643843519094b1e22784431cbd406601984149307007496343678242066c0178366911718c444588c692fb0d6c80c4965830625f44b2815713054b2e02492caa0770a2c027903aa76f18d46a04d45887e3512988c21d053934863718613005609649884aa9960a2aa43548b029547348455153b5a1662232610c10d18414ece0748ff8a763135c2b58510a75f0af425c8e30a75b0e9c1ce83209ff3095c7fc4ead9d5a386a6d3cde7190606046d353ab8c4e4db284cc00d21314ea637e878e95e712a42578af2a74f0db48d853a58a4e39ca9d1c2b71c654e861249258a73f034c98051fb89720af48fd539d8e861f9a9cdc24905920a8a9ccc3af06c20fca92cc3e524b14e5e6fd908b0506482a9cac5d11ac54e4e0378240a723172c3d2538f991239540c68dac945b02ec51647eb8f5e1faa941c2b507a64a0a7dcc2d91f714e2e3d7938aa71b16fc5a8538b87a61faa9c4ce371d460a2c6c14a2d945a30929c3c4c126f54e160a68c60a64716fc99152f9a5f2176a9c1c2eb07b63f3a9c0c2d3249d20ce1ea8832a6fb19d43c2537b8cea1c321fec77b07f94de621e84571959396e72383ed1cb54dce04890e6a0a71ecc829489f86fa227a5cccb991ae54dc67898eff086e3c229b7cee11d9210dc76a536999764da46634d6381a6358a9b5c3c724d94da621b8cde9ed30f141fa46f18de2162a795cf2b1e9210dc7b4502f858e40ba96ec0d322f146561bb92dc880b1634202449389264652953c4af254d4d9e2228cae91071dbc3ea486390c6220a9afc5590fe235ca9a4c3e7269138ae71583f2a6bb02ac68f535987d24b829abcf8716ed4d562cc8bf8a5db04b497647f18fe2176a5bac73b0b022dd29a9c4091da549f61df869f0f1d48861df927ca43f488490f8ca8a4eb0bac93a534d89ce36ba9a4c6b905454cfe39a933d877a0c92910d221088a114477e533b9ca6320c2228e58a67310e4646533783fe4b743b7823ca66b16e4289436985ea0da41eb834ca6670f6c96053318cea1c3a5dac38317694cae1e9920aa64712c42ef52ad8b7e4ab2955c7c10bb14aa668f86e71a154a3e2748deea4370f6c90d4f2d86fa3cb2817c3d9205d227e17584028fbb0274064c89f0fba032293bc38d0131) (ReplayFast.packedGroup 6 0x37d2011c4610ade4f42003c0231cfa001c64880b11cda0b0c74d846d1d121bb415f8d83165e3a8c14081a101ca03fc7fc8d1c834302c473680071922008c73e82bf1b062cbc751846d1d120b0c74d803308c2017c15481d903ee081c0d084531d210afe0038c91004639f40588e6d05863a6c2368e890dda118413f9115276603c44068d1d104a44ec15f82591d3d11b60038c91004639f40588e6d05863a6c31b8611281a3a8c36b846d19ce360a236c0071922008c73e80b11cda0b0c019846100be0aa40ec81f7020e49dc11c40b1800e32440588d8308da3a24083864488db02c46c180071922008c73e86dd1d4644bc218846d09323a6c68e86370dda468236ec0b11b06001c64880231cfa18f436e880b0932347401680ff23423a6c23691069017008c73e80071922017c21884491fe63a6a322c0b11b0600ac0038c91004639f48e4940d1d363a8c32286ad0ffa3fec3638891214a444c6fa844d0f6e3a42322c25304ae478468e40b1800e32440118e7d00be02c47448b5721ea3a6a058c007192202c468e804f004639f4a06810d1d4642c44058ffb00da094c05a40b1809e001c64880231cfa49243fe86c7093242c474480a1a81a3a8a003c0231cfa00740588e6d0c8a3a6c3248905089e112c7488e891fe247246fa8d83014203b40038d1c920b191474d80b11cda186c00e8049004639f491e8d1d0142360c8e48e8901f24ca49978ea3092e094c87f8e9e814303b40504645816239b430d801d0092008c73e863708a2348432288b719d63a7c13e8ea320ce3a22058c01d0092008c73e80b11d36184431b8905216244547518d83225e10c422d8ceb1d11241600e880b0d8e3fec8d492091a0210c4410cd1d0f1744ec74f40b1803a01240118e7d08be02c43c58d8304fe2c443e787cd1ff61b1c68081fb1d3e17d489d91bb1a391e2e0118e7d239244bc74493291d4502c60118e7d08be188432480490162360c8e4912f1d123a8c07c845521623a444088b15247e0d546db8b451be902c63c58e9108aa02c4744478b804639f422f8649003a48fc6fa8b6303bb1dec72e40a184fe008c73e80a11a0201b474f82530c8a077474d4645809218dc22883fb0d8e46a20eec06f055207640fb90ff1d46411411b844f0ef63a42050c27f00922f0c3fe88050d8e0d54858911503f62c447518e9b0c5e10c4227844b1d223a2437c80a1084e2d342624007805609fc924809d000e1ff2058c0231cfa47246c184650c920aa4161862123ba24d468e811304ae02c47518ff50df20024266842724ba1062058c04f10421b2c264402383b202c40ee80231922110c748877b055230ea011c1dd086202c432180570c8a39b40158433086a3a247488023046a39743c5880b10af3fec8e987751d4d1e2e0fd878b21e209f46c18df500b244cc8df464595a602c20eec0b10c86015c15481d90c8a32440ee8e89004611fc42b8e6d167e477474f82771a3a096c83689050ffa1b1c85881fb1d460ad437c8a7e90af02c43228c91083a42f442b82351cb91916058864300ae00743228e891a92347491e80f31a5e1854822827d1d3e2c847514645803a02c43218057218e03e475192cb0c8a1f3c3e68ffb0d8e34040fd8e9f04fa437a6a4c01d01624774736861b1a921f343fe8b1103be360c1298fd29a93190c02b86c7216207ec3c58ea304fa360c37c86c50206027c06f90eb00c22262058c0571d36184485c80b119220074675923d1a923a22058ce9b2172077474480b1241245ec3fe50b99d36190c15481d903ee10c4222843d086e11046488e891cda3a4401180b10066081c90480590ffa360c363878a81633a6c15481d903ee34746a48431088a11046488e91004600b405882069a933474321805722e6324400e91a90d8e2ccc1fd8d8304fa040c04f80dd00c237d46a490b900f946a600e86110f9a1ff4447807b03be0aec33051738c2245cc850c6c7237a44546c141dd8c8642846c181dd1d3618445ac8d2b111e46f468e41dda142360c8d48d1d005a46f407f87fd23be39b423c913b1d3e08d430a8d0104b2397401381dd1b6e0c3c8ac8ea6a35312645698e6c9a571bb432e40238c8604340838d1d1b06095c011878b0c12202c7368ffb15a61ab474d485783fa36dc0dc91a91d4e1dd474841fd8c86015c1b3880b10ae07f469588aaa20f441c85e805b237e026474882350336507472e50bd9cfa08d46fa90bd1cb950768d48db68343017c15481d903ee0b0c2308e9b0132184445b82390342014c6fa532981f24116965904526513f4e08180b48a6b1b5c31880f908ae2cac29a86611cfa011c44b8df506aa4f640008db7031e3f4ca0dc5391d21468e112821304e2393471b909f2346360aa0cc60f045e089410c8e5d1c4238dc00b91a9102a37d4a0bcdb706ce2242a0ac4990cce504e68e93d91b6d50460c781891b6e4f646fa4ae19cba3934755840307da2b8245ac5b90e6641cc34d86950f221df41cd8669116a181a39bc6730e6d503e00484288143028443853f78a0e2e5a81cc00d001205e280dc1bf254a492a7dbc3c7273108261ef8249053a08241df8fb7254a06fc81c4fb7877e0f7c124924b20363eda9e4d3f70e664f228d7c56f235d4cce1da9332a083110c8204c29889230a2888c049222140f61ae903c918f18c446340fb8b82)))) (q (q (ReplayFast.packedGroup 6 0x3a8c328827d0552189489d8d1d01d248244028355082e0024019820d192209045a283411be9031e0638c91008a03b40788e9f227634749d9923101ce1b5c22280091d46405473e40f18dc6340412c8fe8818f001c71b803301ce347406380efa15e39f2073d3b30dc6445c74f40c78c6a184489d8e9f0dc64c3c68040218176010c74d8db70c5a031c010801b1a3a32441098e3704fe445440886c710ba223c0738e7d1a6a3a2423990ee818f031c6488213018e324405d80431d3638dc13f911510221b1c42e888f01ce39f469a8e8908e62142073c0431d3638dc31b862d05522f0c8a3805f08c2193c75182a10dae08a4073865f118e183474f84fd1d4d039e72e8e3700863a6c6db8df506a6060c196880f12ea3a9c85381b0818f18b401f80431d3636dc0768071031a39741088e37222a20441aa80c70862105a038c851086201c4058ce7d08b601de9dd8e8880e3214421892450f9a40849e78e3701da01bc01f80bb05524d0c8e28d351d3e3a8c74492010cfe19449b086f504e21afc0898b170995010e6db80431b0601c472680771cfa0b0c648801b23b238dc0038e21200a01a46fa8b630456397203bc0711c9a36dc03b8e8923ba11c468e80b11c6e214415f8e20816311c4003807990a2388203bc0711c9a01dc1108e37000e08b471040779b6e01c472680431b06014407880791922006c21f863f1c6e02c43bd8e5d1a4e04c43e785f51ff601da058c04300e2129c08d8c911c9a36dc2368e9080f310c423c847519223a4400d863f031e38dc03c87cf0f9a3fec81084210bea01de10f82151cba46dc7104071822a36dc02180b101ce3a246c180ef003601141188227043639747108e3700e20c3403b87cf02b23fec6fa81e108d217d473e8131887e40d2073d1dd0ef6347472e80210466324403882270436388418680e6816302c408ac233192102c674880431b0636dc03780450036063c1188227043639740db8e21061a039c74493cb08aa01e405887cf1cfa3fec22f81e111a218543c5811481cf38dc6c1804523ba347407387cf0f9a3fec36381db03c241b412985f51d3e07ec90093888163011403c87cd2042414410d8e36808736dc058806100b201940318df5192239f471b81311c420e5c00d804302963a4423a90c31d4e077400d83111152191474440b19b6e02c471082151c6e401473e820700ae3a4423a91ef0a0a3a9c1138e4d045a08ac6488e5d003601c418886451d1215bc920464580e2477468e80f300ee15be3e9900b242a3aaa103d005040e39f21cbc2271c99081e0588e21045a324410a8e371b6e063c00d844321b502c66db80b11c6e086c72682071d1247748e48d1d1cfa0afe12b802704423244079804b043e39740388b24840f36dc0588e37043639343108207057e3a4423a8221192203e410f8e5d00e231246db8e5d061a32440ec8ea7064e2d9c466804b035a11a473e42bf9b6e02c471b82070436393415f839708db153c03780f908aa063c468821f036d0afe2a78db7040e086c7268027086211e422f8c911cfa03e40c7804b24822cac3ff87cf1d463a7c7fd829b0de6087c2f08e5d1196235c1578b3a840f129c10d8e4d0c96009c07282071d220afc218847908be324408e8e7d031e012c59587ff16ce3a8c74f8ea70cfe1cf45cb42bf8436081c7488e4d057e0e5e1108c90857f0394253802700de11540c7811d000244ec3e78e9f1ff63402103c0e5094e393423a82211922047489d91d91d3e39f430a82591a8902c60038e4d046632441038e7d08be405c89791c90a3a3a8c744863d0462397405887e908aa506c6fa4207800e3934013862102023a2408491dd08e234741038e9f20da1ff43638b3104fa03740058416840f11c408490028203001c72682331922081c21f80e502024b2c5958d1d0f9e3a8c7fd8297164241b474f4131800e39341198c91003a1884004806100ca37d473e814b1d2211d486690c3083236dc75384e50302047c0984207800e39340118e9b046632441188e5d040e10c421f84551cfa3a4480b912f219a14e428e8ea31b6e47046fa420780463a6c0038e4d046632441188e5d00e20074024807d0f9e1f347fd902123a63a9c1038db722b2117c12ed0511cf9081e0118e9b000e39341188e5d0466324400e804900e201f43e9900b0f9e3fec1868b3b03c2094c2fa8615113a3a7c13e86ff115d02c60038e4d0466324400e804900e201f43e690210a3a22ac8028e7c80e3064c0c68e91219a36da011c0071c9a008c68e8039013e040459c8e9f0dc201c464880b10862114c748822f214e46fc9eb82bf1cb902c602c80071c9a040401c86370c221984448888f1ff61b1c8de8e7d08c202641178e5d203a43c40584071804634740038e4d0202027c59c8e9f0dc2184405d8bc1178a007422b858f1a6e2244447827d1ff61b1c35681e104ba09541cb80711cfa019483540238176001c5e08bc500463244024845701ea211491940238c6e18440038e4d00b204140118e7d087a081c23b8e91012e08bc72e8859234a37d46db81211011081e01980071c9a02641178e5d040e3a4485391bf21f20afe7538df5101e36da103c63710b2469405841a1833636da011c033000e393408280590c6e18442308099093608bc74f8e5d2546008c7488453234a005c058cdb70336) (ReplayFast.packedGroup 6 0x32442228d26810f01dc72e80431d3636dc0ac8e21203a3fec44880a91cfa021c01f801b1c9a48348b58c91087a00cc8df81111d1105660548e7d00ee397400d8e4d00863a6c6db920d044a3242054c0771cba00fc00d8e4d00863a6c6db845d0152388410791ef1c6e1414753880f018f224c6fa40a9807e117404380771cba006c72680431d3636dc308901d1ff622440548c910066429c753865f018e37d4407811f843238da063d1bf247e04443278e890daa3a8a054c08700ee39740218e9b015238dc06391b2815300fc22e90ae810f01dc72e803f003639340218e9b1b6e18d431b86311cfa38dc751845d041e2c4c5528219052a38846fa851d19223f4480e80470302047c19580a880ef006c72680431d36045400d8e4d01ce36dc03b8e2102b207746488049040e002c00480391a3a096475380870ffa2014363835503f64b2c88f827d01ca03746c142598ef200fa103c0771c42010c74d81590c2236dc1038ea72002021a103c03f0c52141420d41dd803608bc726415980ee388400d8e4d018e08bc64840c78862010c74d81f7007e006c7268049088a115c73e8e89018e002c0048039269e34740ac87fd0d8e07ec13e91c72711056601f8db7010e41b475380831d3d031e01f801b1c9a2f0c8e68e9f018e094c12f8d1d21de043c2fd92131f7e20d4280852f0859031e0218e9b1b6e009c0fb801b1c9a1ab43fe86c703f609f406393891fee0562063c6fb0c9e1b0c2fe841680ef006c1118e4c807f006c72680771cba031c0218e9b0036393403b8e5d022a3a4401f8c9108b236dc30881dd225a38da0eec01b1c9a01dc0e5c2171cb9045631b80e7842e38da03bc0771cfa010c74d8e91007e324422c801b1c9a36dc0738e21236646941b18e370c620cac75182951fa1039e0218e9b1d2200fc64880771cfa116400d8e4d1b6e083c71b8b3d06aa225c33293511d121ba475540779b6e3a4401f8c9100863a6c22c804b00ee39748908d2680ef010c74d8db71d2200fc648801b1c9a01dc063c2231c4101de0c78424807f3a4401f8e2100ee006c72680431d3636dc10c822f1c6e469c72e4079a15e38da03bc01b1c9a010c74d8db70882114c73e8e89167e503474f8ea3045e3974445901c807f006c010c2251c99006e0218e9b003601dc73e863501ce14740108e91088201e42398e890dda107c42e91aa8043039c28e80771cfa00846c1801b018e388401f80431d3636dc23b90a71d4e183408a82131d1238dc21e8b59216622aa08ac1070452084c8df8e5d1c6e203c6fa40e78036039c0638e2108ee2142073c0771cfa006c0638e210042360c0218e9b1d22110403c84731d121bb411482131cba38dc42c80e6814703740e580a281e3414471b40e78cca37d444780950426025c8b68e3680f3031c03c40778036031c710846110a1006e0638e210042360c0218db71922006c03b80f11cfa039c218885081cf38dc6488e9b022a0564073864f1d4504566488e370092045474d40f1992201dc71b804900863a6c6db801b088a03c408ace890dda03e490140f180863a6c22280771c6e01246db801b018e388408a81dd1d3e1b8c2c79343112e03cc07841dd9b6e006c01f80431d364d849ad8e90822b010c74d8db700ee38dc306860b1d4e3a7c0418e91167a0d547558897114d039e31b8049007e0a0445b8d2f0c16347474f827120d101de0218e9b1b6e006c0638e21022a3a7c30586e300ee3a8c31880e71cfa11149a1804b0cc203e407988971d1203c668e83552452446c74840e780863a6c03b8ea30c62045474f86e30c16031c71080211b0636dc32b80f102b21984744889706aa039a03bc1151d3e010c74d80c71c4200846c18db70ca2084472e818d03ba39f4078815900ed077622286351166349a0acc45b212d04560638e210042360c0218e9b1b6e0454751829b0ca219fc1088e5d031a300c7448457277504560218e9b018e388436b811506aa225c0ac41db8a0a47ba0acd34710a104560218e9b018e388401f8db701ce3a249a8885126c239f42188e910096446a073c45701f200040c682111cb9031e0108d8300863a6c6db8027000e184471b80c71922056474f862501ce22447fd92090d5a021c68e82531d4e00e45cb90690e5a3a2429a8ea281cf32440038e371d36045473e844516a6012c0738e8924621b5c68e8ea3013e040c8da4115800e38dc74d81d90552195c07881150cae018c91c829b0cfe090419f842f0b9e1b220accc91000e38dc74d802703b20aa43718d01100a3fec1aa889101ce39f432b80f11a82260c3188df51d464dfc91c40f18862425a073c445276d031e0038e371d36031c7fd889101ce3a7c371815901e239f20acc0632359039e0038e370c222cfc7448b591cfa195c8a340c7a4121ab48cf8d1c8043010c74d80211c42184406380e7192211842398e7d1d1234d48598b5881cf031c21880211c42001c71b80431d3636dc013804501da2c4491880e70f9e0d5468e8e9f1ff6225c5cb80871d4e1cb408acea30c621b5c6a040c7804238840038e3700863a6c6db8027018e3a7c3718d011ff622440218e9b01de03c630886350cbd039e0218e9b004238846db80271a0220141aa86e3000e38dc5888b4521da11646fa8e7d16263a42063c0211c42001c71b80431d3636dc01380c70506)) (q (ReplayFast.packedGroup 6 0x1b6c1f6801d08ca0064570401d8436393410a8e21002e39b49248d1d015236dc1108c910046007414182c0816302a46db80171cda0884648801f043e397410d8e4d042a38845888d3f1b0637d48e493d91d12126468e40a9802e39b41108c91003e087c72e821b1c9a0854710818d084620141aa92451b06021c73e91c91d12008c2258632810f10e4693403f8b0e06da011ce89192203e410d8e4c803b005c736801f0c36077c12980351b06027c05b4019802e39b438186fd1c9a470c74f4017802e324400c8e9b003a088471b401d80323a6c00b8c91003708cc1168e4d000e388200cc01d1c42005c648803f08e63a2423b8e910862006473e86350036021c4479021223234d46fa8d83004638dc10c93d91c9a34ac68e4087803a3884308803f0862006403bd07f1cf9007600d81cb007e10c400c8e7d0c6a005c64884771d2200746fa93b52231007600b8c91003a01c61098e36803b005c648803f003604840cd801d1d4e183402d84310032202473e401d8a1e3fba00cc01719220b0c230803f1d35005e00b8e9b00e237d400c8e7d00d2401200cc01b002e3a6c00e8e21045639745e1803d00e237d410a8e37024243347488193088601dc6c1806127b23e4468e80a50032001481987cd0a3a1b1c867832b02fa0734286920680ef007471080171d36006c10a8e37219a3a44221822b1cba064c1cb8b3301da48ec40840718036005c74d90cd1d220074710822b1cba01c473e88ff042a38da038c01b002e3a6c01e91da803b007400d80171d3643347488621007a476c20b8e7d08e23a240388e370296190c6fa81311b06018408040718036005c74d90cd1d2200f48ed8e7d06ae3a9c038821f1cb901c630c801d16be0c3c90e4017803600fc21880171c6e01dc73e863506ae3a9c038846f1d22021c7108425111a064c0c4888f1cba37d4810806706820d0c8094087807e01c42378e91002e38dc03b8e7d0c6a10c407a8211240e019c72e84e510e637d2038c0171c6e01dc01f865b00de006c744848700e2141c9038e2080e3005c71b80771cfa18d400e81311b06018c0438b9d1c99005e0548049007e10c4037801b002e3884965807108de116c7488e7d06ae3a9c8cb888c80e33a2401193ca802f005c01f8431044639348888d1d0036005c18c83911d3e182c01f8431044639343718b431b064f646fa8ce9111e408431b92070a0e3a44a0891190161005e31b803f0862006c72e80712366393471080a901de347413485371d4e18348b58017111e37d481093d903ba043c05a41dd886201bc9e59051000239f40c9845d1d2102a631b803f086202a400d40ef803201242188b4f16c20772038ce5d0cb601bc15480ef1a3a08fc00c803f086201dc73e804b2462388407a806300ce360c6fa818700e103be10380ef00ef01ac03b42078552196c037823e82b337d49ec8d8281df39f472e820701ea018c0338d831bea03b40c380ef02b23a42103c2a90cb64e4a0eece8908de3a4207ac0871c9a01dc73e804b0c6a00fc218801b0422397407a8d1d003203cc054807a83970d5c75340f59cfa18d401f843101ea37d40c381591d2221cc272920682b318d401f8431003611bc9fb8e891d3e22cc92040f580364f646c180ed01de3a44283920681df39f431a803f0862006c0c9800101530d541ab889722d63a9a043c0771cfa18d401f80a91d460a5410b820f1cba3884043801d1d2211bc74481311b0603bc07280f520d63472077d0ed0dc22e5474f40a980ee39f40548e91010e072a054c04b007e006c283846f1d122d6c6be860b1a3a2e5c74f4087832610941078e2080ef00fc218801b08ba116c7488e8900ee3a8c31886d5010e39341078e21003a350444b83551a96360c10b8e5d032634fc0028df527b23472043c03f08b63a2403b845d1d22195c21882a92776006c01e8193031239746fa8121163e0d0400a9077041a2f349834077807e116c744845d1d22195c218801b00ee397410b8e4d277606246fa8b1f06822c8c83b92391f1d01de01f845b1d12117474884310036064c9dd8e4d041e0a547108fd1003a0cac9238ea7172a3a7c5ae8b651a39010e1098e20807f006c8f2803f06b2196c00d91590f0500fe00d91591d4e183472e803f1c4247bc2728507044608a41088e911c9a324471b84590092488c45b888f112a225c75186c71fd60d5488a91111b06347489793d9282213a42b2403f9cba006c0218e3723ca0874648801d042e393401f801b1d2201dc6fa8047031248c43ff882080ef048458f819d00ce0d040bc85d1113613fc85785448087397401f801b22b23a9c3068bc1178a18dc0038e4d045e324400e804900863a4491190bf1122223c44b8ffb0d8e0d5435681e103f601f418483130796090c0c488288087479400d403f803600fc71b80071c9a08bc648845923ca3a4201fc21d19221114077401b815239f40ee80871bea056403b8e5d003639340218e9b1b6e00fc753920d101e047c648403f83ba02a473e80771cba00fc0218e9b1b6e429c2828c9123de111469393451c4107760548e7d00ee397401f80431d3636dc218847708de32447448d2703b70d5444b93b91d55021e0438159807e010c74d86110c1a38840ed8ea6810f02a473e80771cba00fc0218e9b1b6e0564710901d100a0d540438ea7214e) (q (ReplayFast.packedGroup 6 0x3a8c10c8e370046006474d86370dee005c736802b004202a47538d2d03723a446db846b1cfa34d40fe8d83020a0a5c0a986c50ba63e72054c6f70cfe188c00b8e6d0932347413686a28147005c73682251c42006474d860f0c62028c0438e89093234748d08d832076047a043c02100323a6c00b80871cd9028e00c8e9b002e39b401086d501433a24043c47d28323a42010c087014639f405080171cda0084648801f00323a6c307889706aa02a468e80b11d12125c6a58e9f1b0644bc75186310daa03647268ceb0a6a38da06cc0171cda006474d860f00a633946298b471c4200d43f18db6816302a468e80d91c9a043c26480211922028c73e80191d36005c73680a91a3a0364726810f112e0d540508053168e039c44786c70df642bc05840e79786019404f8429098e1504a088b4d1d21036644b8355111e1b1c0518e7d002e39b40108c91003e006474d8b111b0644bc84b8ea30cae34c471b40a980323a6c00b8e6d0042324400f889706aa223c36380a31cfa127424c911f1d3e3a246c1912f212e3a8c32b8e37009234c403d8e4d01ca400a051c0171cda0084648801909be3a6a050ce5d002e39b40108c9100323a6c04388971a5239f41aa8d0d1bea224c3c24087802e39b400c8e9b0c1e41fc33180551cf9015e857823e80ab006474d863700f1014e02480e68063006408a8e9a8043006474d80311cfa18d40108e37002e39b4109821d1c4239740299321234a505a029cdf500aa013e00c8e9b002e2d54736403180f2008602b8e21002e39b400c8e9b044a39340108d830c1e4454363888f244500860108e9f00323a6c00b8e6d0c1e015c71082251c9a00c473e8c131d46013c74486f52611013e00c8e9b002e39b43078b59111e12648508d1c8063015c71082251c9a013c0188d82809f005c73680191d36183c5ab804f1d1222dc050403180be015c71080211d3e0894726803100323a6c00b8e6d0c1e44bc75188b72226014c448888f1bea3f3436391a31a3a12643db8e891d22041c01481a10131008602b8e210062006474d8637002e39b430780210cc222444478fcd0d8e127468e82250452393472e9115224e360c6fa80ff27b246fc6db884b1d21008602b8e2100323a6c371802080af006474d80871122015a043c01d1cfa001c72680171cda00ac00c8e9b1ff61ab41298087111e1b1c05180a91d3e353406c8e890932347408580b481b307dca0690971b06013c05840a98146006474d80171cda183c0158ffb03c21ab47e68285000e393431b806f092e1a4c24e86910e423a2426a82f30e2604443f080fd1271028e00c8e9b002e39b40158ffb0d5a094c0038e4d01461b2c0038e4d00323a6c31b80171cda183c37b87011d463a2424c903b1a3a46846c140a3802e39b474f8497093a3a2468e81110169021e00c8e9b00af005c736860f2445008e00b8e6d00323a6c307885d2449007600b8e6d00323a6c53e80191d36015c892401b83464f7200cc01d1922006400d8e36803b007472e802304563882011c0191c6e007472e80070462393200ec0191c6e012400b8e6d003e0074011881106aa21745b0807d1d22061c6fa846904b9007600e8e21002e39b400f80191c6e10e4227844b1cfa3a4474484692392089c0518df48047006471b8049002e39b400f8023109a214c81087d716c201f403d8e9102fe061c07280d91bea11a473e88ab0a3a45b2011c01d1c42006471b8049002e39b40438e7d015237d423480691d223fd45938e891d4e03b42fa861303f6008c74f40ed802e39b40148497093236dc74f831f1a3902a60438e7d003a388400c8e370092005c736801f065a43c40fc863d04fa3a8c5908e9f092e3a2411391c9014739345b18d82810f007471080191c6e012400b8e6d003e2f0c43c8b31219e37d413e832b0152217c3eb8b61010e01f403d8e911b6e05fc072803b024248dc753861721ba13940a18317063a028c06cc01d1c42360c07683968147018405180d881530064078402384fa006471b82271642308c726401d803238dc02480171cda007c30d801d0cce36dc01187cf0f9a3f347fd902100da07848e98253060a0c2c0548e8901de472412e40ef9d4e187c12980171cda0a1481086c7003238dc0038e4d0c362f045e28d8301624bc474f849d04aa1a3c68e810f1f7e3fd473e8643166222ac7ca828909a620f438940b19c6e3a8c9c491d08153005c73680191c6e001c726801f0932125c68e8e9f006a43fc6298ea3239e360a011c0191c6e012400b8e6d003a007c0378b611a7e01ec7488df501ca008c74494152795008e00c8e37000e3934381847b0991007600c8e37002e39b400f8439089e39f474884691bea1dd40c3832d248e3a9a00cc0171cda088410a821b043e32447108e4d1cba007c00c8439089e112c73e8e911d1211a48e48df51b06061c92288570f9d00660548db7002e39b410a8e210c360884648801f043e397410d8e4d003239f4025923d1a3a02c43e78ffb1a0201b400e8e9f04a6008c87f8b2b1d4502c600b8e6d003e2c4469f8158803b005c73682151c42186c10d8e4d0442324400c8e7d009648f468e801f1a0201b474f825321fe3f4c75186c11b05006600b8e6d0442324400f821f1cba086c72682151c4202c43e787d11ff62094680806d1d3e094c87f8eab1d46) (ReplayFast.packedGroup 6 0x1de43b98791073248aa03dc065202d01e62db879480ef00d4868813e80e30ec4933406d8b7e170452d406b856238c2031c5b3264501561d891f080a73af41998e10809f161469e404b93ca255c0968a0a80930c5439281e0808f188c3408606808b184432f4043830a063c63b4031875e47c2015c3d3118100a62e685b7098617ba012d15f1a11008e1d7913680430f4c3f5401d9f063e1c2e381c7254224aa00cc70d0cfe1c3a00bc0d701aa00547c28592800f19dc16880059a0608fa000c0191d36005c736800108a232442248e89086e39f4a068ea30862015430780051c42089472686d71026006474d80171cda00042288c9108923a2421b8e7d000a38841128e4d281a113474880070a7237d48528070800f006474d80171cda00042288c91086e39f42189156800b001c72e80010862005c73680191d3610dc73e8055089a3a442288c91000a068c0d38df51b6e40743fe86c721e201e2002c0071cba000421880171cda006474d84491d1210dc73e805508a2324402f844d1d22308468e80051c9a42bc0888e3721f236dc80e87fd0d8e43c4063400580323a6c00b8e6d0002114464884491d1210dc73e940d1d4610c430786d70009001e00c8e9b002e39b400084511922112474484371cfa5034751805f089a3a44218860f035608bc6108e4d1a3a1b5c1148e21000b46ec0038257100238dc4128657264e425c6c1400180323a6c0028e8903b6006400b80230042001424484831d1239b4648801f1d36352c6c180650002012471b86570055000600c80170046001464880011cba39b474d8d0d1bea007c7448d4b1b0601f45a7818d2825000600b8023000a3a240008e4d1cda324400f803100a6007444b8355092e126403d8e9f1a3a12cc06c93ca803b006400b80011c9a00c473691751d3500160118c91000a39f4025804e800b000472680171cda008c648802100323a6c2318e91000a18bc31b8631022a38dc7518e5d052a01ac5ca81931fa210bc1078e9f2606388459a8d83008a2d1c3e783551ff6225c03686910cc9001600b8e6d00323a6c30791350042118c74880191d36005c73680231922007c6968ea70002393400e8d830212019401280291a3a00140bf81930312063c72e8df51b6e0c6c10b8e3707f609f406e800b210d00a60008e4d0046324400c8e9b166e02046998e36804b005c736801923363a6a00ec02108c63a4400c8e9b002e39b40118c91003e34b4753860f003a341427288310046324400c8e9b002e39b4022884f1b6e447c5a38d1d02fe064c0c480351cba09ec6fa401d80323a6c00b8e6d0c1e3f0a000c01d1c6e008c64880171cda007c012889706aa2c446c18063004200640008e890906122407c8657008500060118c91002e39b400f8025112e0d545888d8311223fec000849d238634747108103006e416a000c01d1c6e008c64880171cda007c012889706aa2c446c1806300323a6c4488fcd111e4084010860f1d3e011c26086f51d4618c45a58e7d08c63a440148db7000203cc68e905727b21522023ce9f003a38dc0118c91002e39b400f8025112e0d545888d8300c6006474d88911f9a223c81080210c1e011c7518631169639f42318e91005236dc00080e501e6132c68e809f20ae00d49d880dc8003009444880171cda008c648801f112e0d545888d831ff6007471b800123d2504472e8d1d0422492471040478ca20a6c86c4025803a38dc00c8e9b002e39b48898ea30ca2011c74f867f00ee1b2c012829b0d85009600c8e9b004a3a4401080770dda3a242318e7d0c6a005c73680231922007c9088d8280ef00643328e9a808f009474880191d36005c73680210c1e1b8c33086351cfa118c050404380f600ae023842f0a7237d2012c0191d36005c73691131d46009474f86e30cc9009600c8017004600842a78489090a007471b865100d610bc37a9067011e0a64152401d802e39b400c8e9b0c1e488c0118c91002e39b400f80191d36183c6758e890042007473e84631d22012444788970d8e0d5488a8b472222360ca088d1c8047008400c8e9b002e39b40158e3700863a2423e8e91102a00840218e8908ce39f400c8e9b005638dc31b80231c9a005c736888f010e42840128d1c8087010c74f80231c9a00ac71b80071c42006474d80171cda12645ab8d1d1b0609c484f404380323a6c0158e370c6e008c7268021002e39b430786e30cc22d0c4478d83093a34748de8e7d08ce0282015c02100323a6c00b8e6d008618d473e84671d1200ac24b8e9e8057006474d80231c9a008402186351cfa119c74486ed08d63a443188ea3002e39b433288911f9a084c710802b20563a9c394833a8087008c72680171cda006474d860f0086028c36b86ed1d463a24a06808700ed028e0218021002e39b400c8e9b0c1e19844479021010e3a2424b84991d3e3474051846b1cfa34d46c191a1213e09c471040a3802e39b400c8e9b0086183c33080871d12126468e88911f9a3fec0108e911a5a00a47538db701da388404b806d04a600b442a80950165021e00b8e6d00323a6c30788911f9a103c272888f2042008423e84671d2239f4696802922323a9c6db8df503360d9c0908fef1c41010e00b8e6d0056010a011c0171cda008c74f80870143125c74440238042006474d80171cda02841128e210146)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xab415d8a9e8e071aa457346ffa3fe2a82370c2ab120d1b768f889428dab0af448482b714c919e62289226870f025c33c83868d8f05046dc46c38066106a319c5b30c651b06354932a8d6324444a1938b12811ab625789488d27333c70781811bb10e1e1c3823e8d1f135c289868f0131144e019802f0a251a3e02d805f251119c688e85468c8f192411f42d994ae0304556403180620b643234667836e19961ab848488ef1e1423b87868cc7061c632417b82f631946418191191519869a68e8f09da398a32fd16f1ce5195e0f18bcf1f65152e7e890650a95193638680190d91192e4bc80c112d1191e2018389006118ae2e087f117b911de315821485b30b64018406d80da177c43e8f8717ba296c9c58a58806300c44ff43198cee0e3418c4031806211dc5f6927d0e52190c322c7b31435190e0e781fb0c0d18fe2b191ec88ef00c423b863d925a18c63da894088ef00c423b84b10baa132c318863795ce1ebc5744631a6b24b8c30f447780621ecc3da8b0700621ed42ea84cb09624d6497180c708ed163e2c78e9c806300c43ce86308c6b16346c24633895e4e2a318c5f90baa12c45c3462d8ba2059c05946238b7246ba30fc0df0b1a35e230dcacd08122b222c6c58d148d185e1d08b408c2b1cd430646138066121a1c0c2f50ebe0f7c1b783810fca18361928fc91f75182e16e8c388bf3175426585231d1517d63298647090d17ae1e483c51559173e25c9282806323a401889fe8b270ac47b441fd83fa051a018c4b113ce00c41d789b10b822f544eb808f14320af49f6403193ce16cc1d79359143616fc1e48031275e0ac450c808f13ad16462d88a008b1f10dc73f458d81822a722b7c5bf1455126633b84988adb19dc3b045658d3e41ca2a6c14106e236e22a4c4b108f115064a389452716244a29cc5390a8210dc99c45419cea114464345399cbe39942228c8483f30efc39881f88a6b4cec019808086e30dc44754523895e250228acf671eca375c79384ed0c2e1c44024450f8baa12c42638e8a8a1b0ac415e897a8a0f1a14282c0a5091d14061e4887d11122294424813081e70dbc07944ff8d16181a27ec3c9275513de9798c2926ce3c6227ac3c907a6490a272c66b0ce2181a26fc5630abe2bda059c3e5016502a6054936889ab137438e44b38e864e6a1c0c16b274d02161c082c503c6021497244a38962478a035c3af00d512861d7897c85f70bec884449985ba1c1a24bc55f1d2512262af8d6e80b302648df805903a109ae1be87230e6a1eb4940826b23f9038635c80e088f317043e58bdc88ef037c6bc44758e8641741504143802200240a1446d96121ebc585446983fe0dd486a445f877e41f222ec2990539023e34f927d17da1ca404744238d724fd496d85990bae1d543a78423260a423a216cbed0b5510962d9855d0812176c43184a0884716ac93244219d161c047274317816a0c5c68f421b84361e0a1b3c36715de1ebc578439397da02e41c987d4883f2fb49ea8b1b16fe1d5493243938e9e2dfa132c3b1097216cc0558691072624dc2c884a310ca212440d826487270ec443f888910da2124132c265072649b2207c12d032d0996055869104c90fee38c912887f31ed458143f38d424f4a1cbc3770e6a2dba1b3c7b50f662c3a1b1ca4d0d720f9c33b8b7d0f4e1d3c95743558caa1d9a1a1c201010a439a0f2c677071a07921a0c05b02f90cfe1db8fb8866305943ac9194865b0b1c796431f8f8617e218dc4cb1ab10c6616e90f2862f02ac4e443138cee1dfa136c3b704d90c4672589f8861f01d48a2428f85620f14121828f11750c362d9830b856e0152184cbdb1f5605e2182c6c515523a92180cb9f22ee438c18042fd8abe162a170c3dd25810b0e2c29298809f16dc02742c1812e4c2a15fc3dd1f9d0a961e482b307f22d4214cc12505210a5615983c51c610a4603381788513193486c87ac850b037c6c2427b87aa1e240dd8f871f060cc441b427185ea0dac5f3426d85c249ea12cc65304b109a60f192b484bf0efc20990070c521e3a12ec2df25010966217836500ca15a212bc75907c6168412a90910a161ad43589305211e181a12ac2fd171108c62bc8c2f0f5a1cd41c293050eb61e02115cbf90f5a0ef439a859b0b321a6c34a93db0b560e8438e93c70f49088e33b8786843f41cc2b688b50d361a5410ac75b0ea2181a109c24f1f0908266a690d8840f072c7c741fd8d021e4a0fdc6b127e907e6350879483bf059c860408d811a057c042801483bb1d0c98641db979a3e3a0e7c6b5277907361c5858726f9072e06780cb002906e61f28bcd039d06ae15b8022834f033c97d41a1873241f20acc5b927c9054e02f92190a99052e1b780a082631ecc1f9411f87b6432208ad00726821e32087c7290d65042e291892a820b1ccc5d44103884e10a42fd8009082d04062da85e90b421ccc83985eb24a6145207ed40f082903e60a8884281eb08c4117848881e70bd460340f18b9a16dc2f740ef85920822076c3b5209d039e0ff837707be453c14882a681bb13d42c684f681b30ef439a8bf0818f2aac0608a5481672f340eb40b187be07fc14f8d19074e0d645f340a981523cec21c8f58815311442228f2481473e1c7c18c2481430bd499e408f85961acc5f0408787be4b62040ce511cb210dc729407d8b6e) (ReplayFast.packedGroup 6 0x21244dc84fd134a26a41d8813106be087c1de8735070226aa08cc5c10e1627fc08c83c70b8221f44448f871092392c2f1939902921f5c4058545101f4dac4df480b8ebe202c8d8470b8b821c2c9ff821f14251c2e07082d70b8221f44448f871f06212472589ff078e178c9cc81490e160c3c4f08fa3185e1eb410193048e170f1c9cc875f10162f8c8d8870a90170d641b7931910130ec44de4805a5c6135449b8a549003044c04a84c48fff26c43ff86b100da4b8c2e081190b8221f47c38e4b10020f1c0e480bb01de27d2400c5c110fa3e1c7258acb10fa2f7c50347ff811e01b23ebc3c727321e6e4de936b13d91e2e1d889a48e17281c7db89ee8903284c2e084808d6349ac036454590fa3e1c7258ad6861f21f47c38e4b13f5046649b8a18805b046408d802d016d028e2df92ab0f3501b60519409061e01b435889df0f5e2aaa187c5b3014650241878a1a8a8300c4543451b895e2862240c55f25d90c3e03687af0d6212042a0895f01460f6c7e782a900da24541c48523006202d42df87af0baa146c187857517d61cd40a08a2113da2b5c4e588ed06ba04b40558cf0861f23b42a2830f141d146e1c4875f01e605c48a081410a36133c10c8dbe8a8301b4358848100621ebc291870b014601b43588481006224543d787970a8226da3aac3b924dd1c2e46b896d01f625ca2a0c5410abe18ac47645418a8203ec544463f895218fa2b1c4a9096224ca187c56325f20c3a384c4b111a51ac62f980a28d130edc16f927a8ce300c448346139a3e137e05589a489ab16fc52b439187221c22240d25b01450ff64fd928b12c102a612088510151047e344848e80db028c0368481122a0ff42a7811f094e12c446a82eb0cee0e2438780190eaa1e1208fc0a309020ff43eb806d122a137c2d985bf0bbe21f47c383b9023e19c21fec0a3090201b43eb85b30c26129c25484b112660ee49c182eb24f60ff44ca8a4f25162b521fec2eb270624541dc8a33103e482c3a186a50e1a1c2c3349305185e1ca40a0804b09aa377c1d083fc8c27028c3eb806d09021ac401880b50baa184a338c0a3077249bc33846b194360ee4175927b2706162c43e8f870ce325644d88c0513e9184e26388e90fc6356226fc4df132a15744cf448180da2bcc24045459fda23b2240c06d0baa09e62628e8a83e74a941f9827904ee093482a81f30c0d1006338854480db1f5c051806d096224542ba84010902234c24b893a880312bc700849715fd01b63eb80a3122a15d4200925b006201b433a83c1016a1fc42a6406d8b661754265878b0d623d8c2af806d154d120648a867509820bac39693870d3642d424093cd0c26106a200c0a3077210043fec031016a00c447487f18fc6347a3f5c7e11a3d1fa646f80ab13751f8e05589c48fc34fc447742ad855a0ad4547440187b61002344c68907591e2e2d9878b12f11f5ea0480a288033a2c200810924351e9e258892c85b30b644a1456f8f6615ba098c3c902611c4e3da91fa854b1ec415246d58e26039436a438785ce0e1a291c4b10a450c7618e8c1a88d30f7c234434385a20d0a0f2c2dd03c91d8e2a8876281db0f5c07645cf8f5e173a3a9c3cf0f4d11860188a1482a711840a942558ea60952170c3b505c11f461ef8bbc8f9f0fa45fd44818cfe12023e6c3c717e91f2e1bb93368f6f0b4444347a782a24ff23abc57b1f19102e2e2935e85fb115c67540a3814612a450480a3095e27fc20587b3143615d43ab82fd1431102e2ba80a3095e256450c821f08163a4a363c4b1128511e62548ade87831cd461787ad0efa1d6c982438f895e2b9a051c0a308f21ecc1c789df071e1e9c3b292e107320f0483e85b3129e28d4363855f13b11b1e8f6814d13a111e64e9838f81461e9c4ff87b3071e286a206c7b313390e3e3b289b125c20e6483e89590b660e3c205c55f14250e3e1e291ed029a27d217ec6750efa1cc43e740a393ae16cc4ff83c512b20bf43d3840d0b82177c43e88891f0e212472581c70f864e6423c80a3071e060c3db821f08161b1a3dbd38b15ae2b049c58397150911e64ff83c512b21e9c17e840d0b82177c444884927321f0c23c87b70d961f3453887cb12411f363e1879d13991ede4ff83c50f4e0bf44ac840d0b82177c43e8f87111221249cc87c31c9627bc3db839715b110361e28a570b7e4e2c2ef888910921f0c9cc8a5513521e744d2440b88421eb218fc40d08160c7a17ec7cd05fa17042d985df12b221f47c388850eca27d217ec7a7146a1f343d387d105fa4ef474586fb1c9e0aac4d242fd8eca4b841cc82fc8fa31f343d387d10eca0efc17ec96914aa29041598f7d108e41f441f82fd14a11f4e125824d091d1f363b287cc8fa349f45f687cf8e52190a3e6c7a70f9a26342d985df10fa3e1c5658e4b148d1f362e08a468f4f27fc3d393590c891f2e2d9845f12c228a4171927d0d3e1e74396871f09be176c43f8869144627bc508812d21951f0e1e287c28f4f4d644ff87a713ae16cc4e28a1b07620aac8f847c3855638ca3dbca8527162a1a3d3c5b326b227fc2f589d70f4e256450d85bf0bbe222442493990f3a279a3d3ca190f2b4e2c50d478b93364e2c4ce476193a212844e747558d360852396c4c126611c9634887d88e430ec49f3471da54a3eca38cc94112221aa44a1471394ee)) (q (ReplayFast.packedGroup 6 0x24dc829938b10fa1a944ed8f8705924e8418889b4862f0e5c169c0b70b660b4c25880630616222442484fd14da0c5c05b82d300c6222442484fd0b6612c40368a150ade1d2c55885b30962414c3528fbd00c6222442484fd1522018c444884909fa16cc0108ac0862f02dc16980631112212427e85b309620c2c53685b30962414c352869f09310b4e05b83c90b6601b418b831b0ab24e6c905874b0d4a0b4c48c849708ea247c257938b1f7a242a24bc8a1111221241e4920b0d4a4e6c3a185bf1202125c3e18e331ade242c2a6c2a906b2021a23ac5650a990b4e2d9855927361d2c1698475101216cc450888910920f2490586a527361d0c2df8d6f1c5a0d6415486130f860ae455980871525184e2d98a6f14d212bc9c5808714c111d61e485b30ab2482c352939b0e9627844f68fbd095e4e2c4e742d38b6615641e4920b08ea16cc2ac88a11112212443e8f8327361d2c39385bf137a1f0c4f089cf1352034c16944758d4a1a7c1718be086372af418bc3c90b7e16cc1b083af09fa35bc4238559107e24dc58184fd10823e0c95687430b7e0d841e485b3075e35bc2af85590427153c00bc8b515f9001e1bb82d103fe001c00b87db0426417a05bc0b713fd052e39a814a816f02dc18b9063016a1faa18bc0b70ffe0c5c2d985bf0ab2177443e8f83121e1d6c23a83db063641bc30982cd1f9d0c6e47480b50baa41644e280ab06351d6e85d84748c272b5c9c589d0862f01b418b44758b6601b418b872708ea129605a861288eb01b418b85b30b7e15642ee887d1f06459441043fd86e61eea18bc93d08c20c5a182c55921550bae5249385159d0b4e16781ff08ea453a0f8c36f0e6a07c47e48b6d1f0a1f9205bc0b7143508467588308816f0edc18282eb13fe15642de85b300da17542ee887d1f06243c1fe8ad7094a0b4c06993e9042240e45c580b7100200b2252c5b30b7a177443e8f83271a243c54b43fd8ab228649c085b30b7a177443e8f83271a275a1dbc06d1429084606983b70f76129481788b911464db41088bb2860b01b41828a27140e1d6c0bb83fd148a206e0a88df687fb16cc2ac83fc8eb726e42d980f32702277a182c06d05d616cc3ad83050b661c9c4d8430580da49ac18244dd921e27d2175c06d05d64e0c4ff42eb8b66297c40d8a150ab20bac2ee887d1f061374410c727121e26aa40dca070eb7280c4d6872787aa4faa36ec8b50d8f1a6c34a8b6c85d70bac92744dd87fa26e2244c5bd160903ce1e893ea81cf12d42c5406d80da03cc07384af096220a424492e309ba1d6c49746718ce21ed43d789928ce3268c3d9899081cf1754079848901ce1374018806d09964b8c42580b51a2602ac41a40e780da039c2e88d630062122407985d50996502405a857504ca27343d789ca8aeb250c3d788ec8a1f0b445f0448980da1374410850f0aea19c401880e105a21222338c0e1128515d607988210a831ecc4ff450f90421374018806d01c22a1c26e883d01e5122605580b51c3a2ba2207c6a517ee1c1a1e0c35d081d09960558d1282e30adc0b840f392b2206c0794171878638c2079c4dd04ca148c13284dd0d8e1c9c07384dd04ca214c1d880f3076212c42d9892506be4c742af821f127503ce2d983c90b7e12c40b8856301e61d7c2ba891d215a0d84244893a84cb1c9c26e83c10a1e15041328541076216cc4a482b90db9099615b8265160d143e1e0872709ba16cc2df83c90bbe222442488450a1e0ec4185926d02620d7c493450f908a1c9c2d985bf0bbe222442483c109ba00c433889bf13960af47be449787620ebc48043c189ba00c405a83c1043e347c28780ab0aea125c4e343c189ba175410f8e8b0a9a131c33a857507811c9e26e87270a461c9c26e80310baa02d442a88570156428a42bc4dd006220a44e0485589ba23a2429c4b10ce1213e0f482408e4f1374018806d01ce0f9405a884f0e4e4d74472484f80620f943938a76908b4c0c07344dd81ce17446b1806c823313745c440e792b201b49718119105226e407387b3148d0e0647e87af11f5046603692e301ce046401885d5070212c44148845109602ac426c0b52145212e4258a7b0f6a2a3a425c7b30f5e29e2422c11910520e04073803100da211405582d1016a342c15b89fe908b00c44e6883d80621ecc4e047d785a21adc7c4438181ce0464036882907021f5c3adc7b30f6a25221c0c03100da087c05a8835107a30bc39a83bd0f5a4c141c0875b0002211435b8d1b0f321b1a422c7ad185e4c143ad8001077a1cd42e085b31a264ea437a83c11a36153c3cc830f0bb520f61b8814119dd20d63f088318f662392414d09b00d920867ef806c81cf039c40dd2e300d920561e4926c902707fc11e481187924e8a405c3df209d039e08c8031016a039c309c61311b5039e08c85b30b82039c3ff85de81cf170408c8031016a01b443e8f871f06392c68f87e1259224ac7d786a50e8602ec07388e3100b02ac4df47ff896223a2385c0cd01a20052358c377059e07fc04a906082330464358870a8faf4b8c31b47658f661ed4583470b80da4b8c26ac64513fd0466358806d0ffe046426a89ad100a16cc4448849136e12bc4d283b105723df48f889ab0eca26e226ac06d0d621ffc08c80e109aa01b435887ff023226b438593ff043e2942385c0e11112) (q (ReplayFast.packedGroup 6 0x1d0c1b741c5832e07145024197877201fc1ed913e80ff071415f89ff0b6601b40cb8213136e12bc4da85bd0ab2245403f85db136626ac43e888109a6054443587470a560f043a189a926aa4c32109c06d032e16cc1098559029e0bac25791ed079a01fc4fa42eb842601b40cb851b0ab217042d985db00fe1512109c06d032e2894257891500fe17042d982130bb6157c50e407f87720f8c5f8850b0b321cc403f92ce832f0f74594835905d626d44db84af062e15642d985bd0bb622043a3845f22ca26ac0a88197135204b44d942eb96520d641ee85b30b820bac2ac814f061e12bc2ed91ed11020f343a3830522ca0c5c22f89e1025a27da187c2eb0b66146c0a7855923da0f4493489dc85d7208c23042bf80da005c0e282eb14be0d9c15f84af145212bc4db84af0376053c41987f30fea1f1c187891514090c3e4348789095e16cc51084d30fce20e43a5849115ae04ac096814b13d90afe2d982bf0bb6281c4dc83b924de0c3a15fc5b3057e053c1ea91ec86cf289c3d78a2485d715642af8367122a11b215fc7af136d09be1da926e838b071413789ff24b605620e2c26f084601b417582bf142a15642de85b30f4e176c43e8f87148e07144964495896218aa15fc26f05ce0afa23ac73d08e912060a8814f147911f64fa848113cd11d62bf877c86df05442ed8fcb181109be137836f13fd0cee33b82e906ee1c3438780190d362db43bf87290676411a1b7c3db20dd09be0368a5f0be62ba4572836f02ee26b42ac85b3029e0f54419863f1bde1fd43fc882b0f8e230c4f887530b861d2c137852d000218ec3b5876f1be637c42fb916a86df26b418985590f1216cc0dd814f07aa20cc31f91ed0fe61fec434847486271cd43d6836f0d361a545b6831288eb27f44f1847d08ea280223ed0730afe1b7223dcb6d0efd11d6269812d0922165a231c69f0c15117639d8ba688630ec425782b9263504c63898ad681e71b544814017802e04c407985b300da27141d8843116d602e43528a150b7a15642ee888910921f0c600839715ae146c34882b90de110c603680f30b6628542de85590bba21f47c38d7313610ff615989ca872f216c188cb6b13a104c6036801701e60b4c2ea8a150ab204c42578e8b1d26132c262847d08de11ec23180e50862324c7378e9d1cfe007c9894131826216cc2ac85bd0bba21f47c38d73111221244db831116d60e4c18187608263117c2d985590b7a177443e8f871ae62224424887f10d20efc1e2939906220acc7be813107d22dac18b89e0826326cc4d4813113550c467c38d73136e0fa418b89ec86130fa422e856885230fa40de824917b60b240698fab0ad20a4414e42d383f6488493e859917da10b439487a50d6a181a0acc85b171903ce079815913fd07162c681c482b3056407280b50fe105660728017096217548868b8681e7005c03680f302b20b4c57285b30b7a15642ee887d10d60ef45b589f102a241f43ea939d14010b4e0ac80f3002e16cc0368a030b7a15642ee887d1f0e26b45bb80d913e108460a8814f11e9056616980f38422005c2d9806d05d624f405a88e50b7a15642ee887d10fe21a407985d302b205041b888eb172233f45c784d3092a13c2079c0170b6601b449e88db01e60afc16688de85d7496c4ff41ed83da2dfa125c9eb025a2872109c87d1f0e26d4a0189f88423084c12582d3002e16cc0368211142a248c2ac928b11ee06f41f485d31132309c5c583091735084600b806d05d6226416d83e9037a0c4412480d304210c461dd8bd303c60e0c188431787761cd43d68bed0d324f6a188cbff046d0bae00b806d02ee0c4418b82eb103628f40a78df6862f0b241f38bdb04920eec9a49293019a406c952936314610bae2d982eb095e2bba188c1770b662b9440d831085a70b8400b424b8426005c036824b05a50c4654a80f314790b4e2d988e515ca0b4c2ac824907ce0b244f8928b135a06f40698569053a019c89c910885a716cc57285bd0ab20b4c2ee887d104e21ac4f8815108be1f543a18c09156e43841e589d28427084c036831115ca23942d985590b7a177443e8f8701de02ec06981c513590c461fe82128497435c00b4213802e16cc109824b16d60b4e4d680f313a5092e344826d0bf1084e036893d0d122b920f8c24f101504c617a836b03c60c842798b40802f005c50d40b785ea0f840de910904960eec5cf81f0802f02dc00b81310b6612c418589c4826302dc00b806d142a16cc258856f0e960c5c4fa401785a601b405b8311002e16cc2ac88a1111221249cd874b0e860f241098a73076249b40988ad706b20c6e33b87350efd084e2d9855927361d0c2ea836f0e6a3f543c0877f0cf6162200bc311016e01b410985bf0636211c41f8937144a16cc18d8847107e22842a785bf10823e0c956874327fe005a18dc9c9076204c41af89f884270b4c05b806d0b7e084c18d8847107e24dc512431b879227249368a248427084c1cb855f1faa2872109c5bf0b660c6c42088471f0620fc95688a127fe1d0c10943978b664e6c3a187d113b50c6e3e18a8286230b4c05b806d062e16cc188855927361d2c49285b30ab24e6c3a588a110fa3e0c1e4920b0d4a0c6c4e8824905924964410431b8b6615649cd874b11421e7443e8f83271a2b5a188c93d0f3a16fc2d98a25095e) (ReplayFast.packedGroup 6 0xae01589d681cf005c4bc40b78b7e286a015c02b0c2608ac1de87350f1e082405c40a38aba039a044c2ab07f900ae13381f30eca286c0f9802b014604cc2df8089092e1a242d98a19118620fc25785d9142a154450940a38b7e02dc00b806d07be257c4ae85b3095e1aa43ec80a30d1a15447d8895a83e71e74015c1f30c7e1d9450d89c514321a44015426187620aac1304689a71a2b5c4878a24805716fc1d88a190d520244015463f8c8a07cc39a8385092e30fc7b089c50556284c50482e926a507ce1f581f30f6618fc33fc0170ce118fe00b85f683e707cc131c01712c107ce0f980170b7e25344af84af0e4907ce1898735002e01b43d6894d12a6257434683b10556090c48781f3117a0d64436867705d2305413141cb89ba2852044c579039604dc0e58167011206ba305c3b113890c2e41f85da84cf23a4133846106162a443ce80b70c2612c42d98a9b0c161ed44e8842113bd182e54d8a99155e1d2c3d987ec86170c2c4f386130c150c2e4f383c508c21e7405b8613145212c456b87b30b661082133c26707d60c2c36582ed01e619fc48888e10f6a1b2c2ea88dd0f8621047c1938d11de12bc31f467f87d60c2c36580f305da099c33f89d68c7f1cd41c2863e8cff279c25c87b50d9617541c287350c1618fe05c87ad1dca43fc5df84ce8c17182c50d430b861623a2210c74b0fd90c2e2108a9113ba26ec11589df0b660c2a210c2670842279a212c5510bb5108615883eb070a1cd421087b31faa1eb434680b50cfe28542de842504560bb44e580ab1a1510965148a230c7e30fc25880ab084a284233fc23126b228a231fca8f151630fc25887e1084a2a02210c2b1078a1084115935917f2272c50a85af076216f430cc4b11c6110862108a150c3218ee2d78bf88c3318644e58a29061712c418546198b7a0ac41e283130962177c718887d07623e0c2e7c9cd121e26fa210c2311431099e00b8979002e108436582670b9e233494b85b327162364309c3e9062d173e13380170b9e0fa418b897e8b9f099c1df80170842184c4c280210b9e16c43468d691301184e4ce860b8042173c2d7868d0f91099e21086cb07d6005c13387b5170517e61d882a48843005c4cd84210f6617dc0ac89848bef08ac4b04421919225443ce87ad12e212c421045d7806a00bc08945c381a602448ce84c50cf6161c33387828b2f0f1c5cc459589823ea22c4cc831cb2394422892048a6f06dc29b87868adf13048f9455f8736458a0bec00d001205f22a2cdaf1b1e0624632452d999633242208cbc8a57002c98a40439b7a010c6ca818918d1146681c90868a1b002409e450b8fa616b20e5d2ff02c2072a0fdc1fb0caa0a8227ec4c1023503360669306869b0e6c1a644d18d2a1a6c9828215023100ae12182af005602ec5b484d1102d13ce0488fa089a3129c96f449f89ae2ea224cc3650f0511f63948806834f090c3e188191fb504ce0d382f506da04cc10287bc83f707ec2eb92db0b32051a236c2d7012219dc985446986f241cc363900e872b0ba49b941d983b24ad2065d17911322f4c065839501120ba48734237859e11b20f9c3c91f2d078e18f84f0810b1cd4042847d176a004c216413386ea0b6c1df81e305ea2d04190872f026607ca0f3c67303ce09020f6d3e901a605740b192a5092105a61bc875902d20244167914f03fe057c11b8469010e03340f68014892f2dd42c0838501263e7a20fc3e7083d11f6164824908f90a261df81bd0511124604882cf022500fe049803e885b04cc09b8014883f107c2cc92d70f521aec216447d810a1c72236c37520bd0f8e1f187590a160de42d085990d7a1aec12a86070e6246643c6440b9296055c4a941ef83de00521fcd0271082207441387ce87df0ef49ef43df92a61d2c4ae43dd8b9a49821e0d2a504ed0e5e06d92cc856b0ad4213439385d22fa21b7c74b1ff90d9e1b386db22010d9e72486eb1d2d0ce6155802286470b3c3ed430f8426347a182c35b12a50ad69e882b485f709241ef82fa85d7123c89542bf99623c6c65642b58c9e42bc150426784ce25dc28688ca84cf0acc15a88ce84272324055894c8333019c11e419787122ca2024c619009103e67d887410d060c8c1338fe4802f005c0cb80f90eca1ed410983e901721f543a182bf0b7a15641758b6b1faa0c5c3d690ff0cfe16ac3138ad706be0f0c0a88a21139630241d8886f10921fbc41783ef03320ce4154806f03ee08ea175c5590b7a1f543a185b316d627b456b815110ea20b441f851b0bb50afe00b806d032e03e41fc4213832e03e400b87b500da2c0c28d85b3081626da0e2c7b3145103e615f81970b6601b412b822b08464f2450a85bd0ab20b4c17587d50b4a1d0c337869b038a176c253870f13ce27d415480f8838b21f4444882710920c140e289cf042627820e2c361038a4afc1cb4305937a4afc4df42eb88fa26c215fc0170c8a065a109c35f038b0ec41e29400832f065c03f801700da084c0e287af095e16cc50387d50e8627045018b6b0d2216f42ac89f10bb6054443e887f110221ac4308747181214ac500859509a23f542dc8733093e278c203835d1f4e1462109c19700fe005c03681c5095e1ebc109428987260fa405c87d511320a249b2904d173d084e1df85b3140e280c5b5907d0faa16f42ac89f11402)))) (q (q (ReplayFast.packedGroup 6 0xf949f4816325fa0e1404882cf0c2a10bc0698491233a03940bf85d50b0e067c90984c50d9619dc2d58589192636e473f8e9d241e3aa2059c07701660e140b0917901aa035c2168327025208b409b8786825302cc094917882c31cac0b74129816601dc1c28129110602e414b829b047d04de0d188988253035406b86f0816701dc1de80b305ea05941b68c3116f641d4127820b085a089a059c0770baa0e1439a80b309c204a40b081370ac63a2a0b0cbf3098d04a61f281290f8a076a09bc587012e19ec7e3878305f2106a059c3850ba2059c2bc8161016604dc8118326841f16c43b184d3226107ce380878e80ef0c0c10781f3084601dc0f980170606083c6aa840d12a909c64d087b3131d07ce181820f1fc201dc00b81f280ff005c03f407780ee0c0c107801712960edc15f80d904e2258215fc01700da05dc2058df6853330745034291944630744fb4251a062462a03bc303041e09440478303041e09441bd807707ca0c5c33f42519faa01b4181820f04a2035c06a8077002e0a4415f8671213a0a6215fc3e5077a1cd418987910b32074c81c8fbb175a0e0c99f429985220c0c107801700ee0f9433887ad113202e45dc8b7f21fe0c3a148c3031fce083a128c303041e0f949aa8f8e842732c415f8f1b20823e620f5c5bf091101de7ea807681f301b44ae40778606083c03b82cf00ee0c0c10782d100ee0c0c10782c501f105be39c861681f3175426580170e12005c10940778606083c03b80f907ca06f40b792590d6e0ef45d093050f5905be181820f00ee03e41c180d30fae16ac1d3839d064a19dc1c085f681f30c0c107807701f20f940de824907762e8406993a10d5e02bc7d5806d05220a7432886bf173e2f6c14c81b881f30c0c107807701a603e492c806d02de07aa093c48f024d07ae1f2829d0ca206f41de83ad05320c240eb86bf0b32354c3e440f98606083c128807701a60f941c18735179e07ac35183a7037a1f242cc80f903ad192e34b87b68c2f2dfc05c407787061cd40f4865700ee2ed230ac2030cda08fa0f4c01703d118367b18e0f0a423d222fbcfbb27d116ae16b87390e56463c3599258899b10fc7a5416f859e05ba1efc5d5099a4a9c74543d78eea0c9a1c0c08b109d0c8e0c18662861f0e0c5f78b73005e3eea133c267132507a605a830e82df05bc0f44213816a084c68941ff84a20a8a0f4c36b20bd05be0ff832302de0dac0b6824f03d2005207cc3bd01f21832184c3a705ea0c22156cc17055a1b4436b8f6a855b3dbc3718f6c83d307a47e093ac844f0f940de903f1efe0c92112c2c904920eec9b1420f80aa00ac1568017122a1cd41bf83b50e46100c1d083d723fa18541139207044a102c6f8820f18ea378c33c8de885f317fc2fd876685bf192c46942ad855a005c1ef82df0f6617da16fc3df002e0ab402a89d700560be47ea822b078a0c4c1c082de85f3275c1ef8017055a015401582f91faa25aa17cc763111221243e1879d12c50ab615680550b7a147401580170e4e19c439f87ad17f21cd430b80d90b661a642cd85991c0240242d582f90f4a4f3427485db10fa3e1c39e87b513351cf64b38b77130d1c9e00b895f0056275c02a82ad002e26341dd873d20fa1c9a39ec63304c51c9e4b483c501b20e044cb42ad80aa16f44eb82ad002e25544b0895f0bf225321c0c5b10aa2102c4794335802e252a16fc98b183a267a156c0550a3a00ac06c801702ee102c6fb81f392be01fe3da895480ab015403f81f324ea11820f9c07f004201544eb802b03e6227c49e89b501f627220f9c0210e4d01fe0158055004207cc03f825d08c107ce4eb802b00aa0084529807f03e62a3407d925b127907ce3198c41144d01fe1f5807f12b9008602a802125a601b2010c05500da0df44eb802103e60ab416f8030855b496c39e82ad0e8215d2156c7af095e0e043f082ad06691d0607d89ca83e7275c010805503e6496c2d9854912820e0631988ee83e7502402a402180aa275c01581f30e7a496c1c089b70b6600844dc41f380aa275c015925b00621cf44d289b9136e0f4c0f9473d988201b216fc2df080512d625a8e8085671b044db405593ae0acc39e8ae50e4e0e1439a879d045630fc4e485b30556289c02a8a0c8e7b0acc118806c88033f4420041b38cea161c04991f30f0a0d940d9473b8b82177444488490e5f1f0c4e2471d8f1638b236ac5b113650ace15986d5144a01b41c287350e2607160e28a048dab1ed4572806d070a1ebc3da87350e26281a159c71d16061c744eb802b136a16cc50182b30e4e0e1436a84af0c2e4e2c51346d58b66272425786d48e4f005c4ae471d8e3a286202ac4a900a91c9606389408e3b275c03683850e6a1c4c2d9851b0f29185e39a86168e2b1cd41c286178c2e0c5a2b7c6750add1c4e2bc8714868306c41a08f9e8de310b40db46dd8b622762363c4af0d8d1b561d8931a8d8f055c63046bd87620ae42d8908a860326ec15c89dc82671dc454e402b805604ca126c1bd1702093418043fd89722b02099c3fd02651aee75792cc84731ebc4f74005847200148c142af8aa22b8a0f9c2af03e51a262a8893a87fb0ff4015c02b0c7f1dc44ff4613a71a28621fec02b26660f7e00b898c84cf243c4c342098aa22aea015c02b13cd07ce2df86a90d224b12099c01712fd) (ReplayFast.packedGroup 6 0xd6c424808c826726944dc81fb136d03ce05989ed13d226f435e89a8819f275c154835917c62782046c089046e203c56b405399ee0c546ab400780a6086c003405380a6023400380cf0baa216c265852307d2077c399907d142a0e6c05c87d520e611f45bf82590c4a1cdc306819d1a75033e2c08052800f1dc40298007011a28542ea821f1886132c2918139026a18b417680f31dc9001e00384b102bd001e09980cf139a16cc04688dd25a602cc4de89c1075e01c48f889bf000e479a099c0cf25a602340678053016604cc0af83b30b0216f445a874308d2058c18689f10b664a6a0b1ca0713f616cc0b8415f811a23a2099c8e113c60c344f740cf8ee2014c2c0808d0a46175426588e902be27fc09985b902c627d40b28e870b420de40da8513019d058e038830082bf02d413289cc826700ac4ff80f3075e17ac1fa884101a73e0c1308a1a819f06e409a81b0811b033c04680530b020afc4fa408d938a023402980d3122a280c0d092fc81a70234099815f07660bbc029858106b6058c069872110823e0c1438743116a0982069c581037a034c4ed4163a72a28520afc02b272a072a099c053011a16040de8a2701a7174497e816709ae151c84a85b90732057c2d6408d81a609f40158a1b121e2314424813309420232099ca1b121e22f43c480d304fa00ac17783cb178e1ee2069ca1b121e23144248301094204cc18082ef121e22fc415874b079e014c2de83e527d2034c048814902c60cdc19e835903ee3f5c12782cf0539057e32981fc811b1dc453b4053942602349ac877113fe28543b188891092014c046815f00560ebc25085930621057e50a8763111221240af84a1011a0cc44fa415f942a1d8c444884900a6023405989bd27460f0c19889e080a702341f485d300a624f43b1887d10d6057c47281d3029207720afc053127a1d8c444884902be014c49e87631112212404680b311c212841f188e2811b284c046863e82bf23743e188de811b02342f5802b075e0fac2d88053016e23a48f3815f1c5a0fd42a88841142a275c4e293fb103a30f4121828c82bf0fac47491e7016e0ebc2d88a9b0c3102368be8a150b6245f40f5805307ca0b542ee8889109221f47c18279260203540b2815f011a0dd40dc81ad036a00ec3e542798166173c13c8b490567281c48789f084f3279c25088e3102227ea029c053019f4b7410d4071921e0fdc250405394261dc40388053260628543b18889138a21244eb87c313fd014e038802b04f20be450d8053142a153c97f8167019e0aca038c77122fa4e7c0698091016601c44f343018166279a10dcbd70c7e00ac1d789c513ea275c1ad82ab07f1072e0598abc80a727d44e284f5043602dc4208f830f3e1d0c0e58167185615e47e8805285f302cc4f38a1b09ba231442489c504370ecc4ff89d713ea0aac1ad902680e3285405b85b30aa201c416b811b094e176443e8f8309ba286a038c0b70b66146c2ec887d11123e0c424821b09ba27ec5038a2906b60f0c03842d58aa2285215fc16509e507760ee87e68567152c1ca429994ea4ad213cc9ff00562a6c50d8261118a212413c808981120c0213cc3af07e20d6c4fa42618c26275a111c01712b1086e2e789c882971dfc87f87a4816718ec10d822302960c0c05980550056275c1de907d044e1d8c4d94227911221243e189ac84370b840a5830300ee0e1405980550a3a00ac4eb80ed0a9e26e4159821b22e1088e18180b3029600ac4d2421b8e860c6a0a5c63b02960c0c05989d707a201dc1c280550a3a086c7ea822b06360c4c3a182910aa230d4111815713e1086e4e2814b060602cc02a85bd13ae01dc10d8551044e13ac06c8a23144217e45004227860602cc02a89d70296271410d85511faa27dc3638a2084370f442de88f30bba055c44488490f8628144f886c101b2281a0a5c30300ee0e1405980550a3a03b42a7925b029503b65fc859f0b321eb439a87810f0e19cc87f89890cee353435186050d0603b43b3414b8b661cd41de83030166275c1e88077070a0154479814902960bd49278e1506d1076e3e1881904c1052e1e888f323ae055c47140b380ee052c059862309d616e409d83850b021efc26d8340833f21f47c38b771595052e4e280b300ee052c36a819f1366076c2a882311369076e059807703b626b41c2822b063612cc4dc419f8166052c36a89b7043626b41d882b9033e26e425791f084373f7403b41fb857205ba0a5c0770296086c1c2873504620c4c115831b0b661d0c0fd82238b8217749cd887d144e4d5c4fd421b80ee076c11883130456280c14c89f083f7153c11141f18d7207ec93241db877a0df416a414b833e076c509807702960ec42e085b103e228a456b85010417146c2ef41f18b6210c20a5c385077a04a40a541db9426067c50c85b100ee076c7c089fe83b71cd403b83850b8223a425c82bb0bbe21f47c38fdd140e4ae47da874302924e9c4f88c1d114a0ccc5018e3b1c4e15e410d41b389ca1e0a0cfc3e700ee17541c2873517f21eb42cc87ab21fe1e1c2c38af304f105be2df83c90e39058626081b2826304c4471413782ae1f32094c2f5186210b4066c1c103e102ce03b85d5037a0f9405992fd25ba4e7c9f4816301220e1424b82cf0c2a10bc09481b7085a093c066831d256a461c2e1412980ee)) (q (ReplayFast.packedGroup 6 0x15b42bc81f12442166c2cc8401072907c6056805503da15e42b68395071a4ad433b87850f0e419400492e883db02b40e781eb0f66289a00bc017131d073e0568a150233073c97083a10732046426891670c8507ae0568ae4833f16442de89ad1402067c21241e7847227b2056d25b13fe02b40bec7b51431028e0be80a2815b496c05684d483cb155c2a88af683bf16c425484090bb621fc43484f109de0c5470d92071cc1032e0968a00815b088c115842305a64f2412b80cb015a27144eb89f50672279a056c5b30a3a045c0ee80ad08f1032e4d882570846032a0eec5bd033e176a0edd15708520196032811283b306744b7801712d9072e1bb8784837300744c6416f803a088a0b0c07112a505762478bca815b0e3405641358e062ba208bc2af15c902b60568c3e81a70b4c00340ad8126042c1ab8160810b1c0c54e401d800e0214171801d01a6024c085816f0b0e130433a8487270e1cb400c811d00ca1ad48c08b97229611d200ec007010a0b8c00e80d30126042c0b78587098219d42b7811d00ca02bc05692a501c605740d7813508362e5c2fd85fd20f10076042800705c6034c0b784c104d20072069c007010a0b8c048839503ca0e340f38677215e105c05bc53914110216003825d13fe286404280b70b66001c069841f0b820ebc181851b263605a42ef82a9111221243b08759231a42449ea40d38b820ebc08b80070b82146c8f185df017622240778849094227d205bc0b7136206e400340b7816e26c40698936810b28644f3808513ae18cc0038715143502164f38085000d034e00381ed01a621f2094c36d025107262a8820e83730b4c14441b194ce1bfa067c3c7019d069e05782248043147401041a1837e0bea08cc751023101561818054833b05fc00b4171878a4e5a0b5c0e50c3d05a63da8294822b11bc08a41018af60402024c7b5275d009e013804882cf0e2c0da41638aae12d20afc08913bd001e003891502be001c059858707160ee45a4926f07b2025c7e2867b0bc214dc11e91b920c9057e0af92d3000d057e1ef925b000d042e33a859481e705ac7d040c98b7e03ca026c789078e06ec3b184d30aa221f441d93971bf6482c9cd88f3091612340268639019103ce1e48d6e819f0f541e88aa0816306d4051c121028902262d98548803b0e5414d815e800f27fc00e80bb000e02cc04484a50b820f1c0b181c91f0e1fe442088c3016223742d984a28113007405d80b3014617041e3808903923e1c42080cf0b66478c25384a901e6042c4e140cf8b8202ec1e381c91f0e210405985b323c6279c25484a1019d02c61e383b128161f0c719931911c2237c154835b11c602c495b88ee82c70f1c0e48f8710821e6c1d783f502c623747c589ca82c70adc15c88ec81e702cc3e180f28113170400e80bb078e07243fc88c31f0e2104059879b075e12841fa808902c6059c9b58169137d059e0b48ad682c70f1c1fa8089055227d405889cd26d628a2058d2c90d4a02c20afc2e902ce4baa046c8bd0fe621fc04685dc803b27fc00e80b3014623a44f389c5075e0adc9f6401d803a27fa0add1e326360a0c829401d82b600742c088b5043e1d0c23480b3142a028c4f38ffd13e9056e4ff8a190146056c4e24117822e275a0adc5c126d6211c41f8936826f1a943a1854c8217024c33a82990b2902a67c38f83011b042c7da401d93fe0074051808d138a02a4509413386b604da054c0a9076216cc155931b03b20aac0ed849b034d02a618085b30b8202cc0548f87026502a618085b30b8202cc0548133908221f425085dd0bbe157425380cf01e70cec3b040cf94121ac44fa40a993ae178c2e083c703920c041d886cb01ca05fc16b80a90ec6033c0798a1a819f3e0c02681bb0f121e843cf8639026620dc067827b05e61d32099c245048e0322054c2d71f06178c0a483b1078e1704059888910924c642508359015208dc4fd879f0cee40da067c1bb0f1209ec41b82f102b5023605185b30b8204cc1d780cf139624dc257887d11124c6c7c388490bc6128404640cf8b6604cc2e080cf041504ce05989ed086226f208bc2a51435033e1e3887d11123e1c42485e3094238cc046c1490119028e00389b0803b27fc2d9854f0166028c09985c10bba222442480cf075e422c154801d015303cc39782570ec1007606783c70b6617042a783af1ade0d6484582a90bba222442484a111e6052443e81170982024439d815f046e277c4ea801d0cee42bc054415f81220d644f98579072a19dc83d80a8819f153c2d985c10bba222442483c7019e02cc4de8e330f860aa407989d6819f153c06741338146001c2a7816502be26cc099858b0ec612a40b84133934a089c09989a682bf16cc2a7816282670b5c079d349073a07c2051c5b30a9e028c0af854f000e03ca051c5b30a9e001c09980a301e504ce2a78007026505be04984fc8147001c4d989b702de1d8c0518171936a15dc4d7416f800e2694444884909421f0c4d583e3134d05960598a38822f0f1c2e083af0166422c6b782a906b6024408b816524161a940b3d2b50cee0e420b2c33b13f5058e1d78007134a26e42df83c902de35bc155835b134e11b44d540cf878e170405989e9137a27bc2d893c5076214049cb8d6f10fa033c845415f878e17041d7908b0bba23cc6b788890292) (q (ReplayFast.packedGroup 6 0x1594026406d8042067403688c90112039a036c5b30b8206ec0268021000e11841df869f018601b406287890f1e1c7c75089d90aa2134c24981c8818b008c010815e8187237c010800708c216cc06a80c10d120f44010932d11e6207c9058e930a4e0a2c2c38e7f154a38e2026c04d14aa008c06a8a5f0042013449b887d1f0600840508b51134d028601189b880ab0ebc2c9404d93ae01b4066804d004201540118949183a249c17a807706da275c1e880b3077616cc48b89450ec61544269887f22e24cac99688f310d21d143a486ab018a030c0aa831f09de13c438f812b014103364eb806d13ae18cc060c02311dd02ee0118aac80ff008c50d404d809a01b44eb4049875e0122036c0210111013646f80d5127a0f44026806d0b6601fc31980ba80ff24540118021128e154447981570eaa24a2026c02100fe001c1df80d5127a17042d980c10c66307448f83af009a056c0b88945254e153c6b487330d32249c3508b6d1775030601189210d5a25241d7816880ff067401188d90c66235a036c023126224bc319890c8047008403f806d0046073406c4023804205bc011842301b1008e03689d70042030406f8d8500460592060c2d301b102e61dd836d019a04a417a9193186207ba03fc0b30e2a01da036c19d00da008403f80b902de056205cc02102de01fc01085d5252e2e1a03fc06d0042001c03f85a516d6216c5e9831880ff008400e800700da0c0c1f48b6b077e107c3ea874f017101b6010816f01b20304069806d01c20d8c95b8a1501ae01fa069c02101a50366010816f01b1035e2de83af004204cc4a940c1832e00840dc819701da008406b83630181045e06a8a1481db065c01081b9032e00842ea838f170d03662ea84cb0a46008474540d781be18d449640d580421ff2063c0210183001c4aa40bb804223b44ee8089136d02e62e9824c815700840b7406d804201b203fc021000e25a2036c2df0509008e060891c804302ec010876501d90086011806d0f5a2fe439a80770b321c541c2814b0e9e008401580b922f243fc5bf80d701aa1e1c313842d1c2d008601087b5017601fc4db406d80421ed405d807f004601b42ea8117147600ac20f83fd01b1008601080ab018e107c53b40c7818e02ec0108023005605aa055c0c7017601fc010802300da175412984b1016a28144d682bb015600ac05c9179052e132c69c40bb81761914076c02113fd031e01081aa817708ac011807f039e28e203fc02100fe02ec06387b50389031e03f80bb004218da05dc0bb00fe01b429140bb80fe01b42ea80c701da01dc05d87b50e2a036605a8fed214502ee0768077070a070c01080d91faa1cd438980ba81db008c03f80ed0f6a2b02076c07f0042008c06381c302d6107c53580ab01d9031e03f8021018d045e010802300da247c3da891a81db01b42ea807f04a6213203fc0ed096201fa076c0ed02323f5403b83130e6a08c41c28a15063630fc3a18021033e1ecc0f2811713f5067e0e1819e823303b4010802315861ecc55a407f81da008403f40ed845603b40118423279204644eb84b1142a16cc104862a81db08ac0ee40218be6079c0f581f100424ccc0ec402183ce09ac0f38fe103e207b43b881e709be01b405a85f322860dfc01185d5004203b42c384cf1a2507c60f38fe103ce07b403b80230042275c1358bf90b5e0dfc076854f092907b603685f30aea07ae17081e78be6065c01181e683bb008c036891c839f008c0e6c85b005503ee1bb847a804707343d787b501f6008c57441cd839e1ecc0e6802301f618da0e7c1cd00462c1a07dc19d01f60734011895f0f5e258207dcfdd039e0734011806d122a1dc40ee85b1096207ac3d789dd136e18ac07d855108c2272a0f5c5b113be26e431580fb0aa211844e641dd839a008c51087af1445073e03680230aea07362f985410046286a0b1c26d08c6131c0e6928522920e1a056c37916da1e1203fc06d106223ba011c197004601b42ea80ad083e02d429184cb018e01fc3da816280ff008c0cb80ad083e01b406385d50996148c05a807f02c6073c84e8e40839f0aec4e041639fda344a03fc023032e02b420f806d25c6285406385d50996148c05a8d131fda01fc1f1819f0e6616045f9816313f9031e036863c815b01b406380b90d4a1f543a18b6b07d2174c0de81eb03ba1ed4011830317021a1c0e780ad1555031e0f581dd00461ed403685d501be031c29190e483d701b4011863103bb065c4ff41cf877e442438d917682d701b42ea8ae70972132c0b541ab80da24b20becd891ad6149c6c34117879a055c20291ec8217016c0ba40238be6008c4ff40bb942a16cc523811703b9008e03688e904ae0b4c21180230faa02e43a186a513ae02b64fa82b106b6210c0a4856901760a3c4e240238232285412b82d30846008c51a8a970356298a011c119142a095c9e482d30562008c52080fb14e5008e2de835b004602b42d98a51108e12c42a8830a815b0ebc7d2406da4b627fc0be81cf03d61ecc05681ed00da08c456140ad83e202b40fb806c815b0c0c0e781f1033a023c0f587b3015a09c41ca838d256a19dc23683430122080c53a8add085e042c1ad921f15f107ae056801703e207ac0fbc579072a0e3495a86770406448c23b93050bfa2dc200bc06d002d07c60f6806d03da) (ReplayFast.packedGroup 6 0x3b5c22c8ed881a7110c2228ee6819b04143ab40c98af643a2063c5cd0b6e15c43bc837726ea46141cc81d51796029497740c59c1a3c4c0c18dd68187378470981831e2d02fe6d38c75031a363a05ec14f02a2290a05ccb79163a06045c940b3884e2a943234007800e287a055c007097502a60038998814336b46d8843d1b5502260448dad1b621bb46d2409f9b8a023e6eb84371ba101fe046807f11cd02362568a08811333bc6d28da11b5a03dc6d84087813e03fc862407f895a23a203bc7f90b8e3492038c5b70bd101b62db93d480c70f9c91540559d8a3b0421b8ec2803f007c30782fc809b00842c28b170093161494680490b6e17c42f684bf0b42018c50d8a19142a1ec43488a09142610242a98f35200e3dc2024c049160a4a3458187b1150616142db85f10bda168425f806300d6015450640498b0a01242db85f10bda12fc2d0806300d6013454385850b6e17c425f85ed0b42018c035825f097e161457a80911b69015612f809125a901362c285b70be217b42d084bf00c616ec027928d0f62013402a8a2e80d71f7c2149157237206ba026c7b1094e0efc12f87930d1a1f6402682c9056a015404892d5149501567498e7f0a42147c60f8fb4809b1ec43628e931d4a2a8c2a98aa68093161494685b70be217b425f85a100c601345868a8f00922bea026c5850be212fc946804d00aa2a12031c73324aa41ca02ac04f251a015452a836f15ad01562db93d50c0216145f6866d015901365378ab908be2b14024c25f0812154c731403189d24e94000402b987e131a011c007157d00860038a16803b24fc003c023037a00ac1f28007004202cc06c8249059601dc00e83bb17421a7435982a30c962f62011c0230042001c3ce80b28047012400380770062008400e80b300560cb401189ad11b6005c1e485b30099008e0158007004202cc03b80490062307402a801d004601ac4718ad70b66018c25792b9011a21f482991e30e921d144348f8701521a9c05f80bd1f6a0554292806d025604ec0f1829080db008400380b30e6a2ed2035c00700ee0084059801700550156196801713e101260038077006216f401080b30056008c4dc801713f62ddc7c3887d0f3a24dc5144017834202e2003c9e7010e00840b7806d00aa01fc00b8007076e001c010855902c1001e0108007006200ac047802100e20f242df88e300922b5a00bc06d00aa01fc472806b12aa156400b406b80460084018806b056501fe010816f022e01b42ac895900da15442a78021000e0de450983bf0b721ccc0648d6880ab00840b78055004627ec4778a070786098c01580230042001c01885bd011e28a4024c5b300910156036802304c6008c010800700620efc2a88557144628441bc87331ad21a8434c8b6d23220152036c0ab00da2454036807f0186033405080c5033a03340638088818b01fc06180cd014203141db8021207a031a062c9f1018a04c2063c02112a601c406340a188c2034c010819d02c20282069c19d1191033601080070056023c47480310042008c258858b10fa22247c18849121e0acc56b83af1f59030e0368915019a01fc0ce85b301862552066c021000e0efc03685b90e6635a41bc8581019307e434c8b6d23221e0c33683f2818b0d8418240c387920ebc2df802b00424e6c064920b026e38b2043d09b005501b62d98021033a00ac03685bf0bba21f44448f831092031448780c3075e0f249cd80c907ea482c3a1835905521a940668087011e001c4a9408786b2021a066c02107920ebc1fa80c5121e033456b82bd11c5033601083c9075e0fd41548087810e00aa061c0c3018b067401880f8818716cc010806d0b7e177443e8f83033a243c06189f112a60ee401583d900421e8c00340c3805627fc166924e80db16cc010819d0056031400380310b7a17744448849018601b425080d3011e0332069c02313f503360ce80c50baa132c06680d3033a031401885bd0046288c26981de81a7008c50840cd8042001c01582c50cf60b02061c19d018a008c06187711371030e010819d018a001c01582c70b6600c42de85dd10fa3e1c0118b77249e27ea05dd37506a50286011802104ce01ae3e0806280ab15fc0d9402b833a0154015897900630084003801d08c100ae0158055014225e2015c05512f200c401580210aca001a018c02102de02ec02a80c3122100ae010816f01a601ac05d8007019a02ec02a86dd13a6276434f83c9006200ac1d785bd004217542a88e2d24160aa420740bb80aa02ea069c055129d030e2d980c2819b033402a86dd006200ac4e985bf07920122066c05513b9030e2df8055006200ac4e983c900922772035c055004205bc46f4055833a2564010800700aa0cfc0184055818627fc010803100560154423883f00c601aa061c0c30042007447440c3804205bc46440c1825a288a035c19d006200ac010816f018a001c23080c30b7a16cc010816f018212c403540c3818603160118960818701b4050c771006101b60118a0680d700841e2806a806300840b7806d146a01b40188334809b00844d584b1084100c6026806d0042001c05083d311b603143ce8021000e00c401185d502c6030c4d440c58042018a061c889109226b41589160814301b4050408d8b8200840464089843e2852036c02100da001c0f4406d80da))))) (q (q (q (ReplayFast.packedGroup 6 0x256403f8361019501fe4ac89e106be278a029c0210af6160c00c8413200e30dc8c2404f828202d44ac8177147e012c0ad8cec8057008426180190725007e044809e803b157c05d4007800e1a6c34a8021003a2db400c837701f61e143949085260a081432c889306a5007601085b7000e1bf4334930504aa16842f74007803a001c16e804e803b006401084c3230a1c143bb801e800f00743c985b700fe00ac39880190cee1c148398313000e434c056401d80fe014c015873107360e641bb860716da302a003c0b5003a1f8c003402b803219dc38280b520e60c4c8c2801d0fc6001c1bc802a800f0504003407f803219dc382804f00fe07cc3c6839d27e501fe0b0802100321e4c1ce868b0b460e641cd86770e0a013c8398313097a17b41bb85fd082618042b885850ed6109c1a78219028202d429c804b02b633ba029c72904aa166c3c6404f80322f82016c68b0053168c2f6401f8eea1da4973400799de001c05440198042013c2f880190de61dd48c240198b6e00643c8839d073215ec2c19185200e1bdc34a869b0b0a49c40a08959009e01c494a80fb005a1acc15a801f01ce00a40298087142a02d40a8807f011e1dcc06285271ba2353c4028370811302246ea84331b91021e2c182b501ce16142bd814112b2498c043808f019e2852044c43d01d1021e0458773043a0bfc385829c805305dc014801a80a7045c09a401f8b0600648c286f7009e01c401682b50d361acc35b827d0d2a03ec2db8791073e0e741cc857b200e1614938814112b24a54025809d00a60a74002801f010e08a40444053a47208040298177171605e42e6816520520bfa029cd951b3a367c6cd80ab1ac900b600c91850d361a5407d85b70f220e641cd857b0b06401c37b858524e205044ac804f00e24a54016805301ce012c04e801f0ca24db423e86c8803f039c11d800523061dcc81c809b1b2a36746cc8d9f003e364a04ecad102a2285204dcc6d18c6319c43d8c7280a72a94433823b008b00248c1402da52a00648c286f724e21a6c34a80fb181e001403e82290b0a15ec0a089590b06013c03886cb005a01140258ad10c9a18bc029802902ee28fc6ca8d9f19da19746c84053942a056c00d815119d901162c18585008a1aec016804f00e245442db80190f220e642bd9185200e1bdc94a92710036303c002877300fa193431780530b9a075a029ca15028225640c280cf021e0dc40be809d19ed0116016804f00e2160c8a880190af6461480386f70d361614938814112b24a5436580290676022c0bb8c0f03ea0014756877300fa4094326862f142a033c9b78515008a18444488ffb03c24824029402d809e01c42c191510af600648c290070dee1614938814112b24a542db80b501fe0394014833b220600b40b58177181e42dc326809b0c5e043c12580a0821f0314067936f02fa043c09ace0d1c0a10dc704410f829e149c4568eb8819f05bc08b40198af616142c1804f00e249c42db87310ed61de48a880190dee05043c9839b0732282417480cf043240b41a7801b12b201fc04740e98892370a067c41301cd006602787290e621de494a927100321c3c8248004809f1bec37a86f90f5a41cc0c88731021e013c01084c3252a12f40d2841302b6033c2b8877922a214e46079046819f1bd4027802109864a5425e81a502b616dc83981910e62104c575810f0f5a1be437d8155042604d46079047071a05040a291e706e1013e0c887290e62043c37a90730f5a1be437d86a5249e095c01085b709864a5425e8793034a104c1cd8399073e056c0aa8197026a0ddc3c290470e861d7c1a58a15033e013c47885c5019e24b437087e8819f033c0d880e902c5067e4ac819d828242220cbc571032d05569399150826b04d48e58154832f17943b58779069e0d4482486852255064e3c2908916da0d1c1a48b9e83231bd40c7410f8e62043a0c7d1850041061607280b5174a0e5c5d141718e6246120b2c48f0d0a07fa09ac41d02aa10d42208ecc8267088415040a7810214d47cd4023814e0eb2003c007004504c60b28958825b04b40998131026a32fa047c08f26e1045e08b8449087a380a0b7c14f02a229020b5c177009628fc6c741698db21bbc37286e91c92391c87d8e4482cb05040bd4163a63e3eba0b0c5b70041057e06589e2828b05146e18dd5089a374a0adc7e311cd05160a28ddb086a37220a2c4410289056620990072785055e6ad8d47086e35420aacee722d23b5a0a5c1911ca5051621b8dc6818b03140a28f6708663ce20a2c43d086e3ca2062cf471e4611247ab408f818a023c6e281831c09023e21b8449011e060c704413b86d63572038c5c90ae201c209bce1319be06046f04135826610f46684133825a04c4229843b198104c622b8455099904b62968cc908b2110c7a2412b9d2e323c4018e78825311ac8ab40e781ce13dc614937882332cb405c41179c1a382c2198e06820b31ac637844918e103e60c98dee81ef151407b8181031e37ba07bcc8b030a31d2076cff323aa004400481b5035e0e140a240798c5201e2026c5b724e249cc02640e789ee039c22584331981039e659843f1e3902160428135154103861d5850a819b49c42b885b709ae033206ccac1025a288206bc5b727c1035606a92bb19350356838844f08863b1a069d15301a6) (ReplayFast.packedGroup 6 0xf740a0403b8f0e0e2c1b9837f028214642da849e803f008400f84bf00760154943915680ab00840358585077e058400f802100d61e442f2803b021a0b6c02a850900e101561df907d004249c41df81610042007c01d806b0f221dd44ac809b097e01e4083925b14120b6c04f805501de029202ac06b013e008400f8959013605841df8791097e00ec03c925b14124a5416d8055252202962b88177014a029c0548da9086e36aa054c15f030637941f68df6814b030c0538e451b620fb40af40558d8a282405480ad014a0152056c6c51d2e1b1404283611d3a0d9c56040a98d8a029c054808506c22b041b386d71c9d02a66d98ea506ce0362053c0a71411026e0b083bf003e008403587930d32179401d82db021a492c083910b03a20f840d19287013502966e08f151e2e1b6c06c409b80b62e2c093406b877e41f401d8091004201ac938814080e300bc038406b80424a1c01d809102c20efc3c88959013601ac3bb908880d7008400f895900760efc03584bf00f2282493880a48137008400f8959007605842f685cd077e1e4403584bf00f2041c504805b02ee049409d809b0746029411a822127f102960a2824b0ab6197a04dc01f007605841df87930d420b6c086924b04e6026c116819280d7008400f803b077e05840354079806601e202dc05b1832443c0ba406b8f2617b459f918880770efc83e80a500d600841df80a90b9a02ac01d9271016204c2055c1b702f62562054c161004217b4052c06d00d6008400f816105b60efc2f287930f221a3434c8003013a16b428187170a66138c09181ad01022562036d287004101ae010929f077e41f4035403b85b600ec03685d680d70584010801f097e0efc0ac809f014a172450492710eee084c21487df00d601167ec8044814b0584010809f0bd902860d78044813f05841df9374813b4f0424780a50225026e16d810d208501c60a091f701c23eca036c2db015e3ffc295401f80420efc0b0801f26ea17c200fc02108be0efc036929505b600840b0866d24b617c403892710b0a160c4ac81411412056400f9157016502662558a08803f007c06c815f09563cac9b783ed26e1023e06089ee80f3445c03c8416811328242c78e6e80ff121c0968a0880eb498c010405d8906039c504404f84262822025c409141100b601686e70dbe3912016ce4f0dc63a7200cc4270c06180402e40078826401c0b84005800a0e340128021019200142c280070f0e1cc420985b724e61e14799928d252a285400c815b0056154c32f402b8fc624ea00cc0b51a2a2822003c021000a16142db85ed0b4617c400c866f0cd21bf42db91850f261ca41ce84fe800b001c010929524e216dc00c8677005a46143c89081004a001406681010af622d492a870109b2136c1aa802b0a2e48d409e802f047500ae53a915a804b42140104005804249c4015804f06e24a5401689590fc6461434a869b016a001433b8413009600943b98215142a3ccc2ad8156804b0084938802d12b2013c0158371009601d48c2869b08264a543f180190b6e1e4484080b50cee1df40128c5f18b2316c62b8c5d09da1e645804025800e00842b892710056013c1b89295005a1f8c2db8791073a0e6405a80050032006c117821d17d20a7c2f2807f01be338c67f80251a35013e003802124e2050400c85b7005a1e44840839d0732461434d80050cee00ac94a804f0b0615c43b984131412023c38080c702ee022410e8397053e014a044c0b5011231943f0809908a236c204ccdcb1b9a1e646e7408f8e1a08bc082808f1b8a115c6e4408f88a2112c6eb408999e633ec2288c50809f008401691850d2a1a6c33b877d042a013c20982f70d8612f42fa8b84809f008401691850d361a5493880050cee1df410a81410032013c25e80f526f5013e7998145141100b60109271000a19dc015929500321ccc3bc8141005a085c10e870726f6401c85780b50426012c0ad8cf319f233ec628812f19e900b601085b7000a1de439487310032013c98286070f260e74016404f80420064002876d0b6e1de433b86591a7a013a02ec429001e0044a03404f800e00842db80050ef249c4399814124e642140bb9157008b03dc4ac4005808a0224003802112b212f4015929524e216dc0a0808f009e19dc04d85710bca0274346869b0d2a1c04001809f01020014101805d260a0264394800b0efe123c814409f82ee2e2c1f2815c813b0114044808f009e0064287409b808a0224047804f0032143c02280210f0e1e148919271252a1c049828655208d023e022802115d61c04201408980421ccc2bd90730dfa1e1a027c04f004249c40a08007004217340de804512b212f401585b724e617b403f808117162e6c1cc87930f221a5417540819b4e0c8c05f407f80361aec0e8404f800e00840228959097a00ac94a92710b6e006493980c9142a05dc0a0804f011e455c33b9089022a02240408707000a304403f80011b56149c6c7408f9b4e02fc2408151029e0d8451b4089809e05040bb80df0432455c040807f00a7368c6c78d6722be36ca022c0210be2006433b8705000e0084038802b252a49c42c1857b00a6021c0448141009e007c55291570852011411e4089810e001c010857b00322fa416885f3005649c40109295016a0dc406f807f01d5021e078802080ff)) (q (ReplayFast.packedGroup 6 0x8211cd2b3004108de5758020846b4a7c0104231a2160082115d2730041089e92e8020844b49840104223a4fe008210fc8770041086e8ae8020842f35b401042158b920082109c5e50041083e2b58020841715f401042098ae60082102c5710041080e2da80208403172c01041ff8b9a00820fec4bf004107ee2f8802083f317bc01041f78bda00820fac5e70041076604c8ae680ff01fc77e40a3804212fc01f804f0146401c929913b001a03dc05581132132076462241f3819a47e20d5c65b035603a40808ec681ff03fc7658101193503fe06280ff192907c600f8d4c813b1a0404e41ef857239020f6c649215e425c15041eb8af600820f4c2c30041079e74a8d17093a39920f2c5830041078e33b84c883c3381470480cd1c19077e72b8de70a42394a027c485009d05763278065885600fc02f806482b705740ef815b1d8d05460a88c8b1ce6033c73141df82ba056c0828c9683bb00fc727411d9162022e01f808b023907661a2914c81f301bc091818701f1075e6fc86e91bf9075604c808d1281056633d8158823b00e408e41cf9fb243e20e6cc830ef6322a0e4cedf019a3b4a0ddcdeb02e337c40668de882cb3c3c0b88f06824f130c010405580aa0fb4093405582ca01548fc80cf1901015676192171dbd008e011805482973cec0a58cde8357325464b80cd1939038607380e1019632047228ad31c79025604a847f045a50340868107044200fc0d58775031d06ae0d68d07037606aa04ad40d012a07167338e95019a39da0e1cc55019e350a0ddce67019639da0dcc19f1cc106ce3688f731ebe032c7a041b19da63b7c0658eec835f3dbc7ad80cb1e7906b67678edb01963ba20d5cf2f1d663d346c586091d7505460a8810501ce397a0d2cedd1da2032c77541a38346039c0828f248347331c0658cba8343033c7a8415d82ba3b5a0cfcc89019e39c20cdd39100c62f420cbcc8501ae397a01fc06d007e28520cacc8501e232320c9cc7101aa31b20c8cdad1b62030c632415f8322057c07a80f11951064677f8ca702023c4a0afcca301863c0a0a5c0cf1eb104e670680f51c0d03ce0258e60807f0ba4056803e81bb36ac0a58e72808f1dec1eb403f804200fc61680c8807f011c0c88021007e04e417282db02be065c2a78583059e064c26983d50f12053c2e281bb106638943f987f510d21d1c3e381950a52033c06e89c513c603cc4e941978322011c3cb82cf05ca00fc0af817f0282064c2aa80850d8a37720c9c2e515c5011e0c8851d004216dc01f8139029e05fc02382e50326065c47c811102ee05040af8d9700fa4a620cbc19105ca2ba20c9c19103260b94574803f06ba0b9401088f913e1064e17289e2832304e401f82db055235cc3058f870b2e21041af83611e862b043d88191004223e44f0419186c227ba09cc0471361044693c802081e70c1c3dc40a3809e445c098404981e20404666403f815a008405188f912b2028c0108585007e024401080f3009100fe1ba8111007e0082088c09106ea061405580f309e60644088889b0fbe013a088c4f301220dd405580f305d20b9416d813915ce1f7c0279117022204c20c8c18501220dd40798f930322032606480208323024416782e9202e02ac05282e50d8a021409d81899e623c840738cb6826304c40c480e101d2334a0c4ccc3018a3d32003c0c9000d04c666c8f6b01ce3d4a051c131014506162c28020824f324c73780cf1cfd028e4ac806d014504463488a768047008c2d641098212330c66980cb196904260848f2f01ce3c7a084c105019e3d32051c0210b0a011c05692b3024e044406481b5014602aa023c2e900420b6c043810922ba075403685cd037a16dc83e87930f2235343948047225505f664580e1190d05566468155191505e67378e8b018e39fa0b9d213203204720b1c16302e639940638e7482e703c406a8e5e82e3033c655416f9ca639440668e5882d73c4c77f80cd1e1105967698edf019e32820b1ce711cc20334741415d9936033c765415b81ce032c64a4159812e2fcc2c3838d0f0a06d41b2866682af0e34120415581fe32120a8cc87019632120a2ce830202398203cc23f04822a9403c413d9cd639ec0668e988277012c57141358a56105a098c38d12b104be1a9861a825b455c9e8811a823f3a2c73780f1018e047c74e403f8cf600fa093c4bf256504962bd85832545048e6418e570312379a090c04b14a1047e9268e7e822f139c3304115822a39d474680cb1cc9045608a80e101fe397a08ace73019a398a087cd7b1aee032c6ba40298b3a00a2082c44f141104062288a0881ff113450440fb896e282207ac44b141103c62248a0881df156c50440eb8aa62822074c4451411039e2218a0881c3110450440d7887e282206ac43d1411034e21d8a08819f10e450440cd886e2822065c4351411031e2198a08818b116450440c388ae282205fc7b1102902ee29e83fa8167035c01040b187de0082056d2710041029e00f86a2814b188497a409f8022143204dd099210d024e50480d500e6034a03fc447141101e68f7805c80e31584504403f897e161c04981b5007e01fc7d48357093100c6018928e80d715ec2f385e523e9015608f85ac8077048433d803b03360e24808845d189500ee2c1803b0cca04841b280690f0a0e2c1b9837f02e6) (q (ReplayFast.packedGroup 6 0x572003c02f03fa001a017c1fd009a00bc028803f010600d405b8107014628b410e91f9024e012c03281eb15fd028e0178051009a07f405b821f024e2b9c051803f020e0a8404180ab043a47e2055c0ab010601340fe803f019a038c0598e5881c70fb472240b3814600fc083821d054102ae051803f020e0a8401780510106485c10e8e528147049c5554083809a02ac0178051024e03b44ac81fd10a200a401f8131006600f409980e3021a2b0409a8d0704b6028c04180b2826b049c542410d805207f4428803f021a341c4e2410d81da25640fe88510269038e014803f0066044c005810d01c600f4006812701da25640fe8851034e055c56081358d1a028c041908c826702ac098803f03fa0134017805110a200cc086807503fe08ec120853f041904c6093803f03fa02ac4288029222e02be13b80ae821b04340fe8009005200fc88b88511d2639fc74e8e4f1a3e388c9a58ea0821b07f400480ff83d61052076c02903fa00fc09881ef0412104c20a85ff0bfa00342718104815700bc02681fd00a20222032c04d00ad014601481fd00c900be0fe8127005e03b40f8804d00a200a40fe803f040a076a028c02903ce07f401f80e5016e0714083809d019a35d471e8d0f1cd20a0c02887dd0cf90276688849d1cbd01c66d580cd1b5101160f38e7f019a39ba017c0450caa07f485785fb009a04c4017805708264bd420b82450066099202bc1fd022900be0fe8045215e013432a85fb005e104c08a402f83fa42bc0988245005e013c97a84170142348c055402f840607fc0fe810703a200bc02d800d082e38aa022c03f013a01140838a2c808b013404e827d0bf600a40fe803f0226015c0de81350089015e3008029007e044c282804d00ae17ec0fe80710cb2013c20992f5082e043405080ab068a40e2038c601005200fc0898505024e013404e805712b217ec0fe81db021a104c07f807115fd043610a82032019015e01481fd007e04c402b81da813b0134086810703fa027408381fd007e3132086c127007e0a845554105842607d40058009091e01042d640ed8bf607ac20940af9a0e2a12026c04d015e041c110803f024e28b455540af83fa00a401f8113239203b44ac8185015d03b610f812715ce05fc014803f0226472433981fd01da0544081c41325ea105c05080ab044e0982026c1fd007e07b401a80c5009a03b62a781eb0ef601cc02a81651ca647e406781cc809b00fc0fe8035018a07b403a80ed009a2562076c67302fe054420992f5082e02841139098818b00fc0838132815f4f8c0528150806b049c01a402983fa04340818029042a084c057924d02a100de36d8036815f00a41098103021a01160fe809c8053040c08681fd0052080c0fa8151008a02760aa81050202031473140459fe647540768044806b087c573402983fa00d49df8601005202741028426813b00d4014803f021a027408181fd016e1dd43c6406783463d647928101198d00de12c81890196097201ac22b048e019c01b8103021a07f49268151006a02bc3c64035848e07f4081810d249a05440c281fd02060434123924d02a200dc4ac82250ef6020401a91f6848f00dc2d48103021a07f40fb80b70a5e091a057c5a9015d052e37386e30295091e21384290c06004411284e28417093403190fc8347068c06680e91975019e01b81f700ce049c086861d030a1dec4ac80b9014f181405340b983d608142d4806b0a660202033c0b9024e07c40fe842703fa019a05cc20503ed02be27d912a80cf043408180b6806f07dc01f85ad0006049c03380af006e2f245d78bab0dce4bda033c2250b5a07040df8015021a06144ac813f0172082c03383a5075206f4102876f215205da105c1fd0b5a040c0868119016d040e0fe803f21de484c4288039227617f410193bf0206084c27c85ad073e0eac1059316820707f4081810d02fa04340fe91dd0206039e6468e8d01ce39d2081d213044e040a105c275245d07be0fe820b0261068e66f80cf1e7506860d18f350342335a0d6c1ad143505a66f68deb018e37a208fc1fb03d605a401f8173023d05a692d817f04da1b2c01f87df048e007c0b489c503de27fa123c1fb007e091c0bb81731106058a136c1eb03f5081e6e480c318d506a674a8e8501aa39da08cc11912b100be58c81a9005e05b61f0816d040d09ae7648ecd01aa3b1a12fc25f1bad09a663e8c7901e231fa024ccdd009232e2133ced5019a3b22038c07100963adc1408f3084c7426480f410584c6055207fc0ff1d9a3b9c0828c9c84cb426405042639d1a0414732417d82fa03140748e7284c30ddc81c425f9ba203346e2411b842a080c347407b807e455403d811a84bb033c66a42599e9e06240828cc4836345640db41ad8d52275a0cdc60b188d015e104805682af00fc1e04057812204c41c6803f00ad04c6048803f009e21440ab40d382620ab437186d11eaa039c66d407f833606b4069807e835b3bfc0658f08834b06940d686cf0361095e0258aec83373c2c78880c71e0100860cd802084ab4b1c0104007800e0082092c1250041094e9588020807700ec010405b80b60082035c06b0041093e94e8020805300a4010404d809a0082031c063004109369c8802080fb01f40104249a1060082123c8f9004109168a6802084874fbc010423f8ace) (ReplayFast.packedGroup 6 0x4e408080c31c0901566538ca501aa32a2028c1ff03f10116022816a8047000c01f80510045014e0cb80c701ea321a028c26b018e03c476c404380be010a022c045018e03c4786404b800600fc03c40478006022c20c40459e06035477e4043800600fc8aa88670e190106968888e806f27fc06c82b9138900d60238370805f07d410984150826002c2ff85fd280a495a016c02d01aa03c46e1402d9baa031c6e4401f832631ba009c02d003e000c01f8007040a04b4136817902c61dec01781d9002647e2017c003007e39847208e5507da095a016c00304da00a601f8172803f000c01f8007040a04b4136801f01160474092802d0351008e001803f04ce3b8200fc007030a25641028003023e00fc096817902c61dec3b7801f0dde07640098e3c803f0004001816302f205a4136803f1cc2390472a819f07da0cbc110812e8027001c001803f080e031c0bc8163242e1dec729401181d20354637400f800608e2003c1fb0007000c0fe80c88007001c0fe803f001e104c001801f00220614048802f002500460088021815a0502009c02102b50046001895903fa0044007801f0826001c014803f006e004c01180952552127471e40138006049c4ac803703fa00440078413005200fc01a81130026141c03081f504261dec3b78041008500de001812712b200bc0fe8011001e007c2098007005200fc01b80350226141c0308041004207d4109877b0ede010e2d680b9041622e201ac00303fa0044007801f082600a401f8034806f07f40088003001e007c2098029007e008c01ac095045a09dc12d89c4804703dc3bd80808027056c8ea80428007004c09381f1001e00d430386810022496c01f868d0006014401181f504261dbc3ba8185040a1dec4ac85ad00d602e42998107045a0314110879104360d340238053000202a41258e530a4e379a01ac127014d008e093801303e201440fe803f004600440fe81270026001c007841303e2014401a8221045a041c03780290cb600dc095810f1a36387c71a8d5f1cd100de00381fd0db639fc74980cb1cdd00d601b81a0804738fc070803f1c85004e00881fd001e104c003803f0026008c01a80451df23b3c3bd84031cb604ea022c035000e00fc02286cf1c9101160ee8035800e00d437386d11d4900d600380350db63a8201ac01303fa003c209801100523d6c79e8d61019e33840838d8d044208b475f8d5f1d69008e0d28023006a1b6c0d740359eba3cfc0658f7080471b9c0d9402182121b9c0d04013802200a401f88032392044a008c007007e00440108023005e01140098eee8047008400881fd001e104c003803f0046011401a814b19b23cdc0678f52808b004c7bb86db1ee900d60fe800f08260084003803f005a0252011c011007e3912010c03f001e007c00383671d3a00460fe800f0826001c093803f00221a340f8801f008a01440e486d70041007e00f92f08023001c0fe803f0022008c04a802f03561bac0334023800e07f401f86df0dc600bc0e44011800e00fc0098007007e00447bd86d71df1004637586d31ded003e01f8007024e003c4518673002600442fd81fd0046011401a8e96808b1bac3698ef7200e3b4408080cd193e441476e40358db63bcc7778799200e3b340258b00804719cc74e803f000e049c00788a30ce6004c2fd81fd00461b5c77c900700a20722011c03f000e049c00788a30ce6004c2fd81fd1ef6401c02880219e8203347af40138026008436686e31df500860098f790da23bd2009c6cf0dce1b7c7784011824e003c45185fd0bfe001c01481fd007e00840099007082a004400680550209004e3398021024e003c4518012804317ec028400f8bfa17ec0938201001e00843d5839902c2051a009c00703fa00fc1b38088802301cc80c80d30125003e00781f5005e0112007c03f03fa049c5e8801301a2003c438802100220f9c10085ff005200d4022811318660e9c1ce83ab0046015629884e2806b42bc8a8829d075614ea009c1fd202a00a401f8035024e2f4403a85fd008a00849358773030a19cc194895900ae169c2478105002604fc02a40578bfe00a401f804103fa4054022812700421dcc5e88075030a0ca44ac8673040a49ac01a806b00ab2fbc0b780a9009b01c46d84045806a07f43398114806b049c5e88075040200a40fe803f00e6406444d8415001600244388041202a00d42d6802103ea03b419480a0806b07f420a800d0bfe01b42714007806a001c09381fd008a00cc80c84170222228a022c045000e07f4014803f022600d4428823b264a0902022c03503fa2b4c3108073014a07ac9f18102806b013401a8007024e00a40fe803f00ae00bc02a8083000e013401f81fd005200d402b802f00aa0254031804503ce07cc04e4063800e00fc0fe8029006a013402b802f00aa025408380e503ce02740668e3d1a1e35d4031821d1c51018e88a827f101a20945db405580aa1dec05b405580aa059472d91f9093a070a02bc06300ae049c0268029007e0194041c22d015d01960fe815100c700bc003404d800e049c0fe803f03e243647f183e700c6007c87f920102c235fc1ce804d00ae44bc961404d824e001c0f88fe321b20f9c00f80b1158207f403181611afe0e7490090ff006a00fc84981e912b20d8405b816f020e4c42017c02903fa)))) (q (q (ReplayFast.packedGroup 6 0x39a003c0070246006c005846703be094c50a400b9caa0094005401b824603bc003817f003a006c50a401d8246406400e8123000e05fc03f805f21ee422200ec007000a1322001c0050006132200dc20f023500660008006802b0f5403b88328027182c2cb89b880231e143c38f330362013a006d1570229002e0ea84a7049100260fd8001800a000400587790ef60794102818503d6002411f80ad00fa063c017800d25461894816801313fe0364008837720721a4c3d8808e8027189481681908023002c3bc802f046a02b411f80010ef607940c281eb01b2020c01b8015007e021c06181810022075c09b400d80161de40178235015a08fc00480010ef60794102818503d600340098129005a020c01b80228027004c033801581b2020c01b803f1931004e03780f50186081c0418037007e3b32006c00b00021dec0f2814500160024000877b03ca08140f58013001a058a009c00b0ef200bc11a807d015a08fc000877b03ca07ac009822f010e006400f8015006e3b8200cc011001600bc056816100021dcc3bd81e5040a07ac06c802d1b3a2a9400e8042802b1bac3698267227a3b8a009c049195e31bc4ff80d909da1ec40608ac68023002c102818522fd00367458e9d01e2030c7378153192500260c28958800307ac0c2820503ca084c0fa8001025210a40048019038206fc08c8fd900290006001800b0ef60794000800d23ca02da000c00b0ee600043bc877b03ca08140f58011002608a450a9019027a0134388801b0a4e05c200dce19004e397a009c00b0ef21dec0f281eb016e401c0c740118006002c3bd81e5040a06140f58011016e004c81c841480270ddc00540118016079410283770035002e00881e5040a06144ac800b007200a400981f5006a04a40af8187032a3222009c00b040a04a40098213007200a4005818512b2079410281eb00322ec40c38b1c8027002c0f282051e6600f4019803900520794102800b154a06144ac801103d6004c02281bd03fe0062022c15f030e0d4c0218099142a32bc0a78120808702f456d814d14b900f60288033007200a40f28205001606144ac801103d63ccc5528353007a010c025403d942a053c1088a51011a03ca01cc1e51126002a01ac1e5040a002c80b9155030a07ac0fa8fd900f619dc0314029840a00a40f2924d001500ce044800a8053002c00881e5040a07ac0098057042607d45c980188027002c102812880170794009800b002205a4014818512b200d40198205142900ce3b78011005e00ca01ac205142a06144ac81e503d6053c0908013010d00ce01985271dfa060c6e140339e0a060c6e64029802600440f281628027002c0c289590022079401480b702de004c02681830375004e001800d83ca06140f581ce801700440f280130006002c0f180b68017000c0f28205030a46fc005800d2132016c0de8029006621c497784c90a1e1aea019c1f5042608140f580608053079400181e2802706140f282050052004c8df80872131004e008804503ca058c0f28677002500be0c281eb004100a60f2801100a607940dc801183ca08140c281eb23ca0044014895920320202014d09908290046008821300ca07940f5802907c200bc0e940298022084c00181e5040a06140f58029007222c2014c18503ca00440018213005200cc02c4029802207940f591ef040a061411e8241005200d410d9039223a015201ac00303ca07ac320877f1d5e3e6a014c293048500460c28205002200d40ff802900d600e681c81d103a60f947574035802200e401481e503d600d201cc1e503d601ca01ac41500660f8411891ef10263aba014c01103fe022c01483e102da074a014c011007e07940f591ef023a011c2fd8075189d00460c2802900ba07940f591ef040a01ac01c8033007a426406d91eb002200d46d58c6501ae36b2008c1e5030a00444ac406b83ca03fa014c1e503d600a2032c065030a4ddc0f281eb23de08140de8177073e0ea41908b9316f22eac4b28bb080cb06fc0de81e503d647bc102818500ca4264085817511620662032c39f074a0ea41a8876b049d017610281eb03ca03f2022c1e5040a07ac02e80fd0122497c022807100d60794032805681230174044c20503ca4932032c05d24be0114038806b030a08144ac81e503d608fc056877502be060c0c380651b7e019e63580f118e101960a1842880bb497c022806b00ca019c02e406580ca019e3ba823e80cb07940f591ef24be0114038806b030a256400891590282412c1da8bfc804f13b40134045880601940f2818500e201ac102895903d60b9c1668233015a019c094804480cb01c4032408381b203ec1b84045828200b402280d906e2060c07d81e080cb100c10c806480e301ac0c2820503ca07ac038808307b6100c1ff803f0736006c80c85430466058a041d09902ee49448df4071830a01ac0f281eb257a100c038803f0282018a03cc75502ed01c61028185266609bc0bb406ba57a000c0f284c880cf08140f5902d214e17fc2fd8bd10efe085c3b34065869a49ba00fcdd91bae1bac6dd4011803e004202acf9b0efd007e00f8dbf0302063406b8dfe803f004402a8dbf030631fc06a8c7a8023007c0088dd501ae375a031c95903aa4e3a030c5ad225602ec3bf4011803e00440618dd0805b00b412f405784d2) (ReplayFast.packedGroup 4 0x440c78235028203dc59f811714a2008c05a814f19fd00460568215142a002c0008031000e25643b6819c800f002c4ac8001002203e4003818b015a00644ac800b00020044844809f21ee1ccc5f54011800616840008599042a285400580310eda144420880050402117c83980111a9a18141bb8766801708540ff8177001600241bb81ff12b2000410a8013015a026a009c019042a07fc2d0933502f611cc131400b800207ec10a81ff21323eec0bb89590002009400c821503fe42640bb800b003e3eec002832b04a225640008a1508fe0ddc06e82550f0a0d2c1a4875d002615547318e2f1d1a01049904013803200043c287432246085450a81ff0402166452880ad27aa1cc482382a905da463c15386a5002a2ba456383610025007e000801f245a1df41a287868017006410a81ff213200041318151000222c4005402586ee05ea003c0071cad008e00c824f077e00aa00fc47100e5000e000800303f5006e00689588023117c351400f801e0e3400081b4801f003c0008097000a088a006c00104720044940806d046e2cfc1198097001900461c5801b003e01b4008401b8716006a00fc01f00460e2c3c081b7036a00ec8ac815080471da411f401f803e119411c401f8c9201b46b88166803b06b450c401b836e00ec0da400b82fa)) (q (ReplayFast.packedGroup 3 0x2c0018005125a250438c87b1001e2f92008c019040207fc00582d9000a1b1406f801d1b01002e00582011435002e00c8215000a2854005892d12821ec460e8011108202fc4e28c0d11c5004600183d50b760052005c01113fe0af40058215142a30741ea80030b7627d40098841002b3e1c0e3800f8292003a009cf4303360ebc00b89e68023001450c400b800a28643d889fe800f02146c04003800e002c00180010b321684004845b0a221ccc005c0ad000e256400082150282002c0ff8007000208540bb806906ca1f7c217866b0395002e07b915708ce0022003c01912b2000410a8a1503fe002c0038009015a) (q (ReplayFast.packedGroup 2 0x7da001c003122a000c0028215001a07fc03c80030012084c00d800d00424222002c3890007000c0ff89b08007006410a8a150016000c00281ff000e1c9406f80011af6056407580c915fd001e00c800f00220014100800b0d8a07fc06f80130f6216340034013801e004400587f713ad003e00c80110402) (ReplayFast.packedGroup 0 0x181610002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33654 : (runProg 6 (evenMask 217) (s33654,get4 s33654 0) p33654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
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
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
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
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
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
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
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
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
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
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h39 h78 h80 h84 h102 h103 h124 h126 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u17 := (R (R (R (R Z4157 u14 14) u39 39) u78 78) u103 103)
  have u81 := (R (R (R (R Z4158 u14 14) u39 39) u78 78) u103 103)
  have u33 := (R (R (R (R Z4159 u14 14) u39 39) u78 78) u103 103)
  have u97 := (R (R (R (R Z4160 u14 14) u39 39) u78 78) u103 103)
  have u38 := (R (R (R (R (R Z5157 u14 14) u39 39) u78 78) u102 102) u103 103)
  have good : Claims4 f s33654 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z968 84),(R (R Z5141 u14 14) u78 78),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6478,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2511 113),Z7345,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3760,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1155,Z5472,Z1155,Z1155⟩,⟨Z1865,(R (R Z6781 u16 16) u80 80),Z1865,Z1865⟩,⟨(R u113 Z2713 113),(R (R Z7461 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z382,Z4800,Z382,Z382⟩,⟨(R Z1304 u81 81),(R (R Z5822 u39 39) u103 103),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2173,Z6920,Z2173,Z2173⟩,⟨Z2882,Z7690,Z2882,Z2882⟩⟩,⟨⟨Z567,Z4984,Z567,Z567⟩,⟨(R u84 Z1453 84),Z6190,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u124 Z2284 124),(R (R Z7078 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3545,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1025 84),(R (R Z5174 u14 14) u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6562,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2551 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3826,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1197,Z5541,Z1197,Z1197⟩,⟨(R u38 Z1947 38),(R Z6828 u128 128),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u126 Z2778 126),(R (R (R Z7482 u16 16) u80 80) u128 128),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4837,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1354,Z5978,Z1354,Z1354⟩,⟨Z2198,Z6946,Z2198,Z2198⟩,⟨Z2956,Z7737,Z2956,Z2956⟩⟩,⟨⟨Z599,Z5046,Z599,Z599⟩,⟨(R u93 Z1489 93),Z6266,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),(R (R Z7188 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3235⟩⟩,⟨⟨⟨Z87,Z3614,Z87,Z87⟩,⟨(R u84 Z1041 84),(R (R Z5250 u39 39) u103 103),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1826,(R Z6650 u128 128),Z1826,Z1826⟩,⟨(R u49 Z2590 49),(R (R Z7426 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z308,Z3884,Z308,Z308⟩,⟨(R Z1226 u20 20),(R (R Z5628 u39 39) u103 103),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2075,Z6850,Z2075,Z2075⟩,⟨Z2835,Z7633,Z2835,Z2835⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4879 u39 39) u103 103),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1394,Z6050,Z1394,Z1394⟩,⟨Z2233,Z6982,Z2233,Z2233⟩,⟨(R u126 Z2991 126),(R Z7765 u128 128),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5091 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,(R (R Z6341 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u45 Z2386 45),Z7242,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3672,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1116,Z5418,Z1116,Z1116⟩,⟨Z1848,(R (R Z6733 u16 16) u80 80),Z1848,Z1848⟩,⟨(R Z2651 u20 20),(R (R Z7445 u16 16) u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4755 u14 14) u78 78),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1242,Z5713,Z1242,Z1242⟩,⟨(R u109 Z2128 109),Z6874,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2852,Z7661,Z2852,Z2852⟩⟩,⟨⟨Z542,(R (R Z4920 u14 14) u78 78),Z542,Z542⟩,⟨Z1425,Z6118,Z1425,Z1425⟩,⟨Z2257,Z7027,Z2257,Z2257⟩,⟨Z3037,Z7797,Z3037,Z3037⟩⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z5115 u14 14) u78 78),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u93 Z1591 93),Z6402,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2460 u16 16),(R Z7282 u128 128),(R Z2460 u16 16),(R Z2460 u16 16)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z979,(R (R (R (R Z5149 u14 14) u39 39) u78 78) u103 103),Z979,Z979⟩,⟨(R u38 Z1723 38),Z6494,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2522,Z7362,Z2522,Z2522⟩⟩,⟨⟨Z178,Z3764,Z178,Z178⟩,⟨Z1165,Z5490,Z1165,Z1165⟩,⟨Z1870,(R (R Z6785 u16 16) u80 80),Z1870,Z1870⟩,⟨(R u113 Z2726 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z389,Z4809,Z389,Z389⟩,⟨Z1316,Z5839,Z1316,Z1316⟩,⟨Z2178,(R (R Z6933 u16 16) u80 80),Z2178,Z2178⟩,⟨Z2889,Z7697,Z2889,Z2889⟩⟩,⟨⟨Z574,Z4992,Z574,Z574⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6206,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2290,Z7150,Z2290,Z2290⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1029 84),(R (R Z5189 u14 14) u78 78),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6578,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2556 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z247,Z3843,Z247,Z247⟩,⟨Z1201,(R (R Z5560 u39 39) u103 103),Z1201,Z1201⟩,⟨(R u38 Z2041 38),Z6833,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2796,(R (R (R Z7487 u16 16) u80 80) u128 128),Z2796,Z2796⟩⟩,⟨⟨Z455,Z4848,Z455,Z455⟩,⟨Z1359,Z5998,Z1359,Z1359⟩,⟨Z2211,Z6959,Z2211,Z2211⟩,⟨(R u126 (R u124 Z2973 124) 126),Z7746,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z607,(R (R Z5060 u14 14) u78 78),Z607,Z607⟩,⟨(R u93 Z1494 93),(R Z6290 u128 128),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),(R (R Z7192 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),Z5262,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1830,Z6694,Z1830,Z1830⟩,⟨(R u113 Z2604 113),(R (R Z7430 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4733 u14 14) u78 78),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1230,Z5653,Z1230,Z1230⟩,⟨(R (R Z2079 u102 102) u103 103),Z6856,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R Z2839 u103 103),Z7644,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z512,Z4900,Z512,Z512⟩,⟨Z1405,Z6066,Z1405,Z1405⟩,⟨Z2238,Z6995,Z2238,Z2238⟩,⟨Z3016,(R Z7775 u128 128),Z3016,Z3016⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5096 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1557 29),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2409 109),Z7251,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3708,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1133,Z5431,Z1133,Z1133⟩,⟨Z1852,Z6752,Z1852,Z1852⟩,⟨(R u124 Z2659 124),(R (R Z7449 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z356,(R (R (R (R Z4760 u14 14) u39 39) u78 78) u103 103),Z356,Z356⟩,⟨(R u84 Z1246 84),(R (R Z5731 u39 39) u103 103),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2151,Z6894,Z2151,Z2151⟩,⟨Z2857,Z7668,Z2857,Z2857⟩⟩,⟨⟨Z546,(R (R Z4929 u39 39) u103 103),Z546,Z546⟩,⟨Z1440,Z6134,Z1440,Z1440⟩,⟨(R Z2268 u60 60),(R (R Z7053 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3080 124),(R Z7807 u128 128),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z5120 u14 14) u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1595 93),Z6418,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2482 u128 128),(R (R Z7297 u16 16) u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1017 84),(R (R Z5156 u14 14) u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1752,Z6518,Z1752,Z1752⟩,⟨(R u49 Z2526 49),(R Z7382 u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3794,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1175,(R (R Z5513 u39 39) u103 103),Z1175,Z1175⟩,⟨(R u38 Z1925 38),(R (R Z6791 u16 16) u80 80),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u38 Z2750 38),(R (R Z7472 u16 16) u80 80),(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨Z398,(R (R Z4818 u39 39) u103 103),Z398,Z398⟩,⟨Z1323,Z5907,Z1323,Z1323⟩,⟨Z2183,(R (R Z6937 u16 16) u80 80),Z2183,Z2183⟩,⟨(R u49 Z2895 49),Z7705,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z581,Z5008,Z581,Z581⟩,⟨(R u29 Z1473 29),(R Z6231 u128 128),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2303 45),Z7174,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3581,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1033 84),Z5224,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1818,(R Z6598 u128 128),Z1818,Z1818⟩,⟨(R u49 Z2576 49),(R (R Z7417 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3861,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1209,(R (R Z5590 u39 39) u103 103),Z1209,Z1209⟩,⟨(R u38 Z2045 38),Z6841,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2815,Z7533,Z2815,Z2815⟩⟩,⟨⟨Z483,Z4858,Z483,Z483⟩,⟨Z1376,Z6018,Z1376,Z1376⟩,⟨Z2218,Z6966,Z2218,Z2218⟩,⟨(R u126 (R u124 Z2983 124) 126),Z7750,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨(R Z614 u80 80),(R (R (R (R Z5065 u14 14) u39 39) u78 78) u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z6306 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),(R (R Z7196 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3273⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1083 93),(R (R Z5285 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1834,Z6714,Z1834,Z1834⟩,⟨(R u113 Z2614 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z332,Z4741,Z332,Z332⟩,⟨(R u84 Z1234 84),(R (R Z5664 u39 39) u103 103),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2083,Z6863,Z2083,Z2083⟩,⟨Z2844,Z7648,Z2844,Z2844⟩⟩,⟨⟨Z522,(R (R Z4908 u14 14) u78 78),Z522,Z522⟩,⟨Z1409,Z6086,Z1409,Z1409⟩,⟨Z2243,Z7002,Z2243,Z2243⟩,⟨(R u124 Z3028 124),(R Z7781 u128 128),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5103 u14 14) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1567 29),Z6362,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2421 109),Z7257,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3353⟩⟩,⟨⟨⟨Z146,Z3726,Z146,Z146⟩,⟨Z1140,Z5442,Z1140,Z1140⟩,⟨Z1856,Z6758,Z1856,Z1856⟩,⟨(R u124 Z2668 124),(R (R Z7453 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z363,Z4769,Z363,Z363⟩,⟨(R u29 Z1260 29),Z5742,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2158,Z6906,Z2158,Z2158⟩,⟨Z2864,Z7674,Z2864,Z2864⟩⟩,⟨⟨Z557,Z4952,Z557,Z557⟩,⟨(R u84 Z1444 84),Z6154,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u124 Z2274 124),(R (R Z7070 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3087 124),(R Z7826 u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z927,(R (R Z5127 u14 14) u78 78),Z927,Z927⟩,⟨Z1628,Z6438,Z1628,Z1628⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R Z7301 u16 16) u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3531,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1021 84),(R (R (R (R Z5168 u14 14) u39 39) u78 78) u103 103),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1762 u97 97),Z6542,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2531 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z189,Z3800,Z189,Z189⟩,⟨Z1192,Z5528,Z1192,Z1192⟩,⟨(R u38 Z1937 38),Z6821,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u126 Z2769 126),(R (R Z7476 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z403 u80 80),Z4826,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1347,Z5962,Z1347,Z1347⟩,⟨Z2187,(R (R Z6941 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u113 Z2933 113),Z7733,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z5031 u39 39) u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1484 93),Z6246,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),Z7178,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3216⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1037 84),(R (R Z5239 u39 39) u103 103),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1822,Z6622,Z1822,Z1822⟩,⟨(R u49 Z2586 49),(R (R (R Z7422 u16 16) u80 80) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3880,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1216,Z5613,Z1216,Z1216⟩,⟨Z2050,Z6845,Z2050,Z2050⟩,⟨Z2822,Z7597,Z2822,Z2822⟩⟩,⟨⟨Z500,Z4864,Z500,Z500⟩,⟨Z1384,Z6034,Z1384,Z1384⟩,⟨Z2224,Z6974,Z2224,Z2224⟩,⟨(R u124 Z2987 124),Z7757,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z618,(R (R Z5072 u14 14) u78 78),Z618,Z618⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z6322 u16 16) u80 80),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3645,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1108,Z5294,Z1108,Z1108⟩,⟨Z1838,Z6727,Z1838,Z1838⟩,⟨Z2626,(R (R Z7438 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z347,Z4750,Z347,Z347⟩,⟨(R u84 Z1238 84),(R (R Z5686 u39 39) u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 Z2115 109),Z6869,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2848,Z7654,Z2848,Z2848⟩⟩,⟨⟨Z533,(R (R (R (R Z4913 u14 14) u39 39) u78 78) u103 103),Z533,Z533⟩,⟨Z1413,Z6102,Z1413,Z1413⟩,⟨Z2249,(R Z7015 u128 128),Z2249,Z2249⟩,⟨(R u124 Z3032 124),(R Z7786 u128 128),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z883,(R (R Z5108 u14 14) u78 78),Z883,Z883⟩,⟨(R u93 Z1581 93),Z6386,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2456,(R Z7271 u128 128),Z2456,Z2456⟩,Z3382⟩⟩,⟨⟨⟨Z163,Z3741,Z163,Z163⟩,⟨Z1145,Z5460,Z1145,Z1145⟩,⟨Z1860,Z6769,Z1860,Z1860⟩,⟨(R u84 Z2673 84),(R (R Z7457 u16 16) u80 80),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z372,Z4774,Z372,Z372⟩,⟨(R u93 Z1287 93),Z5778,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2164,Z6910,Z2164,Z2164⟩,⟨Z2872,(R Z7681 u128 128),Z2872,Z2872⟩⟩,⟨⟨Z562,(R (R Z4971 u39 39) u103 103),Z562,Z562⟩,⟨(R u124 Z1449 124),(R (R Z6174 u16 16) u80 80),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 Z2278 124),(R (R Z7074 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3094 124),(R Z7839 u128 128),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R Z5132 u14 14) u78 78),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R Z1632 u16 16),Z6458,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7335,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z969 84),(R (R Z5142 u14 14) u78 78),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6482,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2512 113),Z7353,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3761,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1158,(R (R Z5482 u39 39) u103 103),Z1158,Z1158⟩,⟨Z1867,(R (R Z6782 u16 16) u80 80),Z1867,Z1867⟩,⟨(R u113 Z2714 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z383,Z4802,Z383,Z383⟩,⟨Z1307,(R (R Z5824 u39 39) u103 103),Z1307,Z1307⟩,⟨Z2174,Z6922,Z2174,Z2174⟩,⟨Z2885,Z7691,Z2885,Z2885⟩⟩,⟨⟨Z568,Z4985,Z568,Z568⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6194,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u124 Z2285 124),(R (R Z7080 u16 16) u80 80),(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u124 Z3102 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1026 84),(R (R Z5177 u14 14) u78 78),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1789 u33 33),(R Z6566 u128 128),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2553 113),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3829,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1198,(R (R Z5543 u39 39) u103 103),Z1198,Z1198⟩,⟨(R u38 Z1948 38),Z6829,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R Z2783 u102 102),(R (R Z7484 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u65 Z441 65),Z4838,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,Z5986,Z1355,Z1355⟩,⟨Z2199,Z6950,Z2199,Z2199⟩,⟨(R (R Z2969 u60 60) u62 62),Z7739,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z600,Z5053,Z600,Z600⟩,⟨(R u93 Z1490 93),Z6270,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),(R (R Z7189 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3237⟩⟩,⟨⟨⟨Z88,Z3616,Z88,Z88⟩,⟨(R u29 Z1044 29),Z5254,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1827,Z6658,Z1827,Z1827⟩,⟨(R u49 Z2591 49),(R (R Z7427 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z314,Z3885,Z314,Z314⟩,⟨(R Z1227 u20 20),(R (R Z5631 u39 39) u103 103),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2076,Z6851,Z2076,Z2076⟩,⟨(R Z2836 u103 103),Z7634,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z509,(R (R Z4882 u39 39) u103 103),Z509,Z509⟩,⟨Z1395,Z6054,Z1395,Z1395⟩,⟨Z2235,Z6983,Z2235,Z2235⟩,⟨Z2999,Z7769,Z2999,Z2999⟩⟩,⟨⟨Z724,(R (R Z5092 u14 14) u78 78),Z724,Z724⟩,⟨(R u29 Z1554 29),(R (R Z6342 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2394 45),Z7248,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3675,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1117,(R (R Z5423 u39 39) u103 103),Z1117,Z1117⟩,⟨Z1849,Z6748,Z1849,Z1849⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7446 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4756 u14 14) u78 78),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1243,(R (R Z5725 u39 39) u103 103),Z1243,Z1243⟩,⟨(R Z2133 u97 97),(R (R Z6886 u16 16) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2853,Z7663,Z2853,Z2853⟩⟩,⟨⟨Z543,Z4922,Z543,Z543⟩,⟨(R (R Z1437 u20 20) u60 60),Z6122,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2260,(R Z7030 u128 128),Z2260,Z2260⟩,⟨Z3042,(R Z7802 u128 128),Z3042,Z3042⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z5116 u14 14) u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1592 93),Z6406,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2461 u16 16),(R (R Z7294 u16 16) u80 80),(R Z2461 u16 16),(R Z2461 u16 16)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z980,(R (R Z5150 u14 14) u78 78),Z980,Z980⟩,⟨(R u38 Z1729 38),Z6498,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2523 49),Z7364,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3765,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1167,Z5493,Z1167,Z1167⟩,⟨(R u45 (R u38 Z1879 38) 45),(R (R Z6786 u16 16) u80 80),(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨(R Z2731 u125 125),(R (R (R Z7467 u16 16) u80 80) u128 128),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z391,Z4813,Z391,Z391⟩,⟨Z1318,Z5842,Z1318,Z1318⟩,⟨Z2179,(R (R Z6934 u16 16) u80 80),Z2179,Z2179⟩,⟨(R Z2890 u128 128),Z7698,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z575,Z4995,Z575,Z575⟩,⟨(R u124 Z1458 124),Z6210,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2297 45),Z7153,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1030 84),Z5208,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6586,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2557 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3847,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1203,(R (R Z5562 u39 39) u103 103),Z1203,Z1203⟩,⟨(R u38 Z2042 38),(R Z6838 u128 128),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2802,(R (R (R Z7488 u16 16) u80 80) u128 128),Z2802,Z2802⟩⟩,⟨⟨Z459,Z4849,Z459,Z459⟩,⟨Z1360,Z6002,Z1360,Z1360⟩,⟨Z2212,Z6961,Z2212,Z2212⟩,⟨(R u124 Z2976 124),(R Z7747 u128 128),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z611,(R (R Z5061 u14 14) u78 78),Z611,Z611⟩,⟨(R u93 Z1496 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),(R (R Z7193 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1831,(R Z6698 u128 128),Z1831,Z1831⟩,⟨(R u113 Z2605 113),(R (R Z7431 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z328,Z4737,Z328,Z328⟩,⟨Z1231,(R (R Z5655 u39 39) u103 103),Z1231,Z1231⟩,⟨(R (R Z2080 u102 102) u103 103),Z6857,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨Z2840,Z7645,Z2840,Z2840⟩⟩,⟨⟨Z513,(R (R Z4904 u14 14) u78 78),Z513,Z513⟩,⟨Z1406,Z6070,Z1406,Z1406⟩,⟨Z2239,Z6996,Z2239,Z2239⟩,⟨Z3018,Z7776,Z3018,Z3018⟩⟩,⟨⟨Z767,(R (R Z5098 u14 14) u78 78),Z767,Z767⟩,⟨(R u29 Z1564 29),Z6350,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2411 109),Z7253,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1134,Z5432,Z1134,Z1134⟩,⟨Z1853,Z6754,Z1853,Z1853⟩,⟨(R u124 Z2662 124),(R (R Z7450 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z357,(R (R Z4761 u14 14) u78 78),Z357,Z357⟩,⟨Z1247,Z5733,Z1247,Z1247⟩,⟨Z2152,Z6896,Z2152,Z2152⟩,⟨Z2858,Z7669,Z2858,Z2858⟩⟩,⟨⟨Z548,Z4930,Z548,Z548⟩,⟨(R u84 Z1441 84),Z6138,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2269,Z7060,Z2269,Z2269⟩,⟨(R u124 Z3081 124),Z7818,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z5121 u14 14) u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1606,Z6422,Z1606,Z1606⟩,⟨(R Z2483 u80 80),(R (R Z7298 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3506,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1018 84),(R (R (R (R Z5165 u14 14) u39 39) u78 78) u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1759 u97 97) u102 102),(R Z6530 u128 128),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R u49 Z2528 49),(R Z7387 u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z185,Z3795,Z185,Z185⟩,⟨Z1180,Z5517,Z1180,Z1180⟩,⟨(R u38 Z1930 38),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u38 Z2753 38),(R (R (R Z7473 u16 16) u80 80) u128 128),(R u38 Z2753 38),(R u38 Z2753 38)⟩⟩,⟨⟨(R Z400 u80 80),Z4819,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1325,Z5915,Z1325,Z1325⟩,⟨Z2184,(R (R Z6938 u16 16) u80 80),Z2184,Z2184⟩,⟨Z2916,Z7706,Z2916,Z2916⟩⟩,⟨⟨Z585,Z5011,Z585,Z585⟩,⟨(R u29 Z1474 29),(R (R Z6234 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2305 45),Z7175,(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3582,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1034 84),Z5225,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1819,Z6602,Z1819,Z1819⟩,⟨(R u49 Z2577 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3866,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1210,Z5594,Z1210,Z1210⟩,⟨(R u38 Z2046 38),Z6842,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2817,Z7547,Z2817,Z2817⟩⟩,⟨⟨Z488,(R (R Z4860 u39 39) u103 103),Z488,Z488⟩,⟨Z1380,Z6022,Z1380,Z1380⟩,⟨Z2219,(R Z6970 u128 128),Z2219,Z2219⟩,⟨(R u126 (R u124 Z2984 124) 126),Z7752,(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨Z615,(R (R Z5066 u14 14) u78 78),Z615,Z615⟩,⟨(R u29 Z1505 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (R Z7198 u16 16) u80 80),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,Z3274⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3641,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1095,(R (R Z5286 u39 39) u103 103),Z1095,Z1095⟩,⟨Z1835,(R (R Z6716 u16 16) u80 80),Z1835,Z1835⟩,⟨(R u113 Z2615 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z334,(R (R Z4743 u39 39) u103 103),Z334,Z334⟩,⟨Z1235,Z5666,Z1235,Z1235⟩,⟨(R u45 Z2084 45),Z6864,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2845,(R Z7651 u128 128),Z2845,Z2845⟩⟩,⟨⟨Z524,(R (R Z4909 u14 14) u78 78),Z524,Z524⟩,⟨Z1410,Z6090,Z1410,Z1410⟩,⟨Z2244,Z7004,Z2244,Z2244⟩,⟨(R u124 Z3029 124),Z7782,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z5104 u14 14) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1568 29),Z6366,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2424 109),Z7258,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3355⟩⟩,⟨⟨⟨Z148,Z3729,Z148,Z148⟩,⟨Z1142,(R (R Z5446 u39 39) u103 103),Z1142,Z1142⟩,⟨Z1857,Z6762,Z1857,Z1857⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z7454 u16 16) u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z365,Z4770,Z365,Z365⟩,⟨(R u29 Z1261 29),(R (R Z5764 u39 39) u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2159,Z6907,Z2159,Z2159⟩,⟨Z2867,Z7676,Z2867,Z2867⟩⟩,⟨⟨Z559,Z4962,Z559,Z559⟩,⟨(R u124 Z1446 124),Z6158,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2275,(R (R Z7071 u16 16) u80 80),Z2275,Z2275⟩,⟨(R u124 Z3088 124),(R Z7829 u128 128),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z928,(R (R Z5128 u14 14) u78 78),Z928,Z928⟩,⟨(R Z1629 u16 16),Z6442,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R Z7304 u16 16) u80 80),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3534,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1022 84),(R (R (R (R Z5171 u14 14) u39 39) u78 78) u103 103),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z1763 u97 97) u102 102),Z6546,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u49 Z2532 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z194,Z3818,Z194,Z194⟩,⟨Z1193,Z5531,Z1193,Z1193⟩,⟨(R u38 Z1940 38),Z6822,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u126 Z2771 126),(R (R Z7477 u16 16) u80 80),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R Z404 u80 80),Z4827,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1349,Z5966,Z1349,Z1349⟩,⟨Z2188,(R (R Z6942 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u113 Z2934 113),Z7734,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z593,(R (R Z5032 u39 39) u103 103),Z593,Z593⟩,⟨(R u93 Z1485 93),Z6254,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),Z7179,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3232⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3594,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1038 84),Z5243,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1823,Z6630,Z1823,Z1823⟩,⟨(R u49 Z2587 49),(R (R Z7423 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,⟨Z1217,(R (R Z5625 u39 39) u103 103),Z1217,Z1217⟩,⟨(R Z2055 u39 39),(R Z6847 u128 128),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2828,Z7613,Z2828,Z2828⟩⟩,⟨⟨Z501,(R (R Z4876 u39 39) u103 103),Z501,Z501⟩,⟨Z1385,Z6038,Z1385,Z1385⟩,⟨Z2229,Z6975,Z2229,Z2229⟩,⟨(R u124 Z2988 124),(R Z7758 u128 128),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5088 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1531 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2382,Z7230,Z2382,Z2382⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3647,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1111,Z5297,Z1111,Z1111⟩,⟨Z1845,Z6728,Z1845,Z1845⟩,⟨Z2628,(R (R Z7439 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4751 u14 14) u78 78),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u84 Z1239 84),Z5694,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u109 Z2116 109),Z6870,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2849,Z7655,Z2849,Z2849⟩⟩,⟨⟨Z536,(R (R Z4914 u14 14) u78 78),Z536,Z536⟩,⟨Z1414,Z6106,Z1414,Z1414⟩,⟨Z2251,Z7016,Z2251,Z2251⟩,⟨(R u124 Z3033 124),Z7787,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R Z5109 u14 14) u78 78),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u93 Z1582 93),Z6390,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2457 u16 16),Z7272,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3385⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3756,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1147,Z5463,Z1147,Z1147⟩,⟨Z1861,Z6770,Z1861,Z1861⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z7458 u16 16) u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R Z377 u16 16),Z4780,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1292 93),Z5785,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2165,Z6911,Z2165,Z2165⟩,⟨Z2876,(R Z7684 u128 128),Z2876,Z2876⟩⟩,⟨⟨Z563,Z4975,Z563,Z563⟩,⟨(R u84 Z1450 84),Z6178,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u124 Z2280 124),(R (R Z7075 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3098 124),(R Z7845 u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z5137 u14 14) u78 78),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1653 u80 80),Z6462,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2506 113),Z7336,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z971 84),(R (R Z5144 u14 14) u78 78),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6486,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2515 113),Z7354,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3762,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1160,(R (R Z5484 u39 39) u103 103),Z1160,Z1160⟩,⟨Z1868,(R (R Z6783 u16 16) u80 80),Z1868,Z1868⟩,⟨(R u113 Z2719 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z385,Z4803,Z385,Z385⟩,⟨Z1309,(R (R Z5827 u39 39) u103 103),Z1309,Z1309⟩,⟨Z2176,(R Z6931 u128 128),Z2176,Z2176⟩,⟨(R Z2887 u128 128),Z7695,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z569,Z4990,Z569,Z569⟩,⟨(R u124 Z1455 124),Z6198,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 Z2287 124),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1027 84),(R (R Z5179 u14 14) u78 78),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6570,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2554 113),(R (R Z7411 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3830,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1199,Z5547,Z1199,Z1199⟩,⟨(R u38 Z1950 38),Z6830,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2787,(R (R (R Z7485 u16 16) u80 80) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4841 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1356,Z5990,Z1356,Z1356⟩,⟨Z2205,Z6951,Z2205,Z2205⟩,⟨(R Z2971 u62 62),(R Z7740 u128 128),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z605,(R (R Z5058 u14 14) u78 78),Z605,Z605⟩,⟨(R u93 Z1491 93),Z6278,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2321 109),(R (R Z7190 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3617,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1050 29),Z5257,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1828,Z6662,Z1828,Z1828⟩,⟨(R u113 Z2602 113),(R (R Z7428 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z317,Z3886,Z317,Z317⟩,⟨(R u84 Z1228 84),Z5634,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R (R Z2077 u102 102) u103 103),Z6852,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R Z2837 u103 103),Z7637,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z510 u78 78),Z4885,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1396,Z6058,Z1396,Z1396⟩,⟨Z2236,Z6992,Z2236,Z2236⟩,⟨Z3011,Z7770,Z3011,Z3011⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R (R Z5094 u14 14) u39 39) u78 78) u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z6343 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),Z7249,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3679,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1119,Z5427,Z1119,Z1119⟩,⟨Z1850,(R (R Z6749 u16 16) u80 80),Z1850,Z1850⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R Z7447 u16 16) u80 80),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z353,(R (R Z4757 u14 14) u78 78),Z353,Z353⟩,⟨(R u84 Z1244 84),(R (R Z5726 u39 39) u103 103),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2136,Z6891,Z2136,Z2136⟩,⟨Z2854,(R Z7666 u128 128),Z2854,Z2854⟩⟩,⟨⟨Z544,Z4924,Z544,Z544⟩,⟨(R (R Z1438 u20 20) u60 60),Z6126,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R Z2266 u60 60),Z7037,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3044,Z7805,Z3044,Z3044⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z5117 u14 14) u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1593 93),Z6410,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2466,(R (R Z7295 u16 16) u80 80),Z2466,Z2466⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z988 u81 81),(R (R Z5151 u14 14) u78 78),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u38 Z1730 38),Z6502,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u49 Z2524 49),Z7371,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3773,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1169,Z5495,Z1169,Z1169⟩,⟨(R u45 (R u38 Z1880 38) 45),(R (R Z6787 u16 16) u80 80),(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨Z2734,(R (R Z7468 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z392,Z4815,Z392,Z392⟩,⟨Z1321,Z5849,Z1321,Z1321⟩,⟨Z2180,(R (R Z6935 u16 16) u80 80),Z2180,Z2180⟩,⟨(R Z2891 u128 128),Z7699,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z579,(R (R Z5004 u39 39) u103 103),Z579,Z579⟩,⟨(R u124 (R u84 Z1459 84) 124),Z6218,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2298 45),Z7163,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3578,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1031 84),Z5211,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1815 u97 97),Z6590,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2558 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z276,Z3854,Z276,Z276⟩,⟨Z1204,(R (R Z5565 u39 39) u103 103),Z1204,Z1204⟩,⟨(R u38 Z2043 38),Z6839,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2809,Z7522,Z2809,Z2809⟩⟩,⟨⟨Z475,(R (R Z4851 u39 39) u103 103),Z475,Z475⟩,⟨Z1368,Z6006,Z1368,Z1368⟩,⟨Z2214,Z6962,Z2214,Z2214⟩,⟨(R u126 Z2978 126),Z7748,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z5062 u14 14) u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z6298 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7194 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3632,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1077 93),Z5271,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1832,(R Z6706 u128 128),Z1832,Z1832⟩,⟨(R u113 Z2612 113),(R (R Z7432 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z329,Z4738,Z329,Z329⟩,⟨(R u84 Z1232 84),Z5656,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z2081 u103 103),Z6860,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2841,Z7646,Z2841,Z2841⟩⟩,⟨⟨Z518,(R (R Z4906 u14 14) u78 78),Z518,Z518⟩,⟨Z1407,Z6074,Z1407,Z1407⟩,⟨Z2240,(R Z7000 u128 128),Z2240,Z2240⟩,⟨(R Z3023 u60 60),Z7777,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z768,(R (R Z5101 u14 14) u78 78),Z768,Z768⟩,⟨(R u29 Z1565 29),Z6354,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2412 109),Z7255,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3351⟩⟩,⟨⟨⟨Z139,Z3719,Z139,Z139⟩,⟨Z1137,(R (R Z5435 u39 39) u103 103),Z1137,Z1137⟩,⟨Z1854,Z6755,Z1854,Z1854⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z7451 u16 16) u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z359,(R (R Z4764 u14 14) u78 78),Z359,Z359⟩,⟨Z1251,Z5734,Z1251,Z1251⟩,⟨Z2156,Z6901,Z2156,Z2156⟩,⟨Z2859,(R Z7672 u128 128),Z2859,Z2859⟩⟩,⟨⟨Z550,Z4933,Z550,Z550⟩,⟨Z1442,Z6142,Z1442,Z1442⟩,⟨(R u124 Z2271 124),(R (R Z7068 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3082 124),Z7819,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z5123 u14 14) u78 78),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1624,Z6426,Z1624,Z1624⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R Z7299 u16 16) u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3527,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u84 Z1019 84),(R (R (R (R Z5166 u14 14) u39 39) u78 78) u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1760 u97 97) u102 102),Z6534,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R u49 Z2529 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3797,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1181,Z5521,Z1181,Z1181⟩,⟨(R u38 Z1931 38),Z6819,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u126 Z2762 126),(R (R Z7474 u16 16) u80 80),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R Z401 u80 80),Z4820,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1327,Z5954,Z1327,Z1327⟩,⟨Z2185,(R (R Z6939 u16 16) u80 80),Z2185,Z2185⟩,⟨(R u113 Z2921 113),Z7719,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z587 u16 16),Z5020,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1477 29),Z6238,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2306 45),Z7176,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3585,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1035 84),(R (R Z5227 u39 39) u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1820,Z6606,Z1820,Z1820⟩,⟨(R u49 Z2578 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3868,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1211,(R (R Z5600 u39 39) u103 103),Z1211,Z1211⟩,⟨Z2047,Z6843,Z2047,Z2047⟩,⟨Z2818,Z7557,Z2818,Z2818⟩⟩,⟨⟨Z489,Z4861,Z489,Z489⟩,⟨Z1382,(R Z6026 u128 128),Z1382,Z1382⟩,⟨Z2220,Z6972,Z2220,Z2220⟩,⟨(R u126 (R u124 Z2985 124) 126),(R Z7753 u128 128),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z5067 u14 14) u78 78),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2356 109),(R (R Z7199 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3284⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3642,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1102,(R (R Z5288 u39 39) u103 103),Z1102,Z1102⟩,⟨Z1836,Z6720,Z1836,Z1836⟩,⟨(R u113 Z2616 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z340,Z4744,Z340,Z340⟩,⟨Z1236,Z5671,Z1236,Z1236⟩,⟨(R u45 Z2089 45),Z6865,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2846,Z7652,Z2846,Z2846⟩⟩,⟨⟨Z525,(R (R Z4910 u14 14) u78 78),Z525,Z525⟩,⟨Z1411,Z6094,Z1411,Z1411⟩,⟨Z2246,(R Z7008 u128 128),Z2246,Z2246⟩,⟨(R u124 Z3030 124),Z7783,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z5105 u14 14) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1569 29),Z6374,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2435,Z7259,Z2435,Z2435⟩,Z3357⟩⟩,⟨⟨⟨Z159,Z3733,Z159,Z159⟩,⟨Z1143,Z5454,Z1143,Z1143⟩,⟨Z1858,(R (R Z6764 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u124 Z2671 124),(R (R Z7455 u16 16) u80 80),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z366,Z4772,Z366,Z366⟩,⟨(R u93 Z1281 93),(R (R Z5767 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2160,Z6908,Z2160,Z2160⟩,⟨Z2869,(R Z7677 u128 128),Z2869,Z2869⟩⟩,⟨⟨Z560,Z4967,Z560,Z560⟩,⟨(R u84 Z1447 84),Z6162,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u124 Z2276 124),(R (R Z7072 u16 16) u80 80),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3092 124),Z7833,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z934 u81 81),(R (R (R (R Z5130 u14 14) u39 39) u78 78) u103 103),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1630 u16 16),(R Z6446 u128 128),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2490 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3536,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1023 84),(R (R Z5172 u14 14) u78 78),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1765,Z6554,Z1765,Z1765⟩,⟨(R u113 Z2549 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3823,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1195,(R (R Z5534 u39 39) u103 103),Z1195,Z1195⟩,⟨(R u38 Z1943 38),Z6823,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2773,(R (R (R Z7478 u16 16) u80 80) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4830 u39 39) u103 103),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1350,(R (R Z5970 u16 16) u80 80),Z1350,Z1350⟩,⟨Z2189,(R (R Z6944 u16 16) u80 80),Z2189,Z2189⟩,⟨(R Z2942 u125 125),Z7735,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z594,(R (R Z5035 u39 39) u103 103),Z594,Z594⟩,⟨(R u93 Z1486 93),Z6258,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),Z7180,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3233⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3596,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1039 84),Z5247,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1824,Z6638,Z1824,Z1824⟩,⟨(R u49 Z2588 49),(R (R Z7424 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z302,Z3882,Z302,Z302⟩,⟨Z1221,(R (R Z5626 u39 39) u103 103),Z1221,Z1221⟩,⟨Z2073,Z6848,Z2073,Z2073⟩,⟨Z2831,(R Z7617 u128 128),Z2831,Z2831⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4877 u39 39) u103 103),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1386,(R (R Z6042 u16 16) u80 80),Z1386,Z1386⟩,⟨Z2231,Z6976,Z2231,Z2231⟩,⟨(R u126 Z2989 126),Z7759,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5089 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z6330 u16 16) u80 80),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2383 45),Z7231,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1113,Z5299,Z1113,Z1113⟩,⟨Z1846,Z6729,Z1846,Z1846⟩,⟨(R Z2649 u60 60),(R (R Z7442 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4753 u14 14) u78 78),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u84 Z1240 84),Z5697,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u109 Z2121 109),Z6871,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2850,Z7656,Z2850,Z2850⟩⟩,⟨⟨Z539,(R (R Z4915 u14 14) u78 78),Z539,Z539⟩,⟨Z1416,(R (R Z6110 u16 16) u80 80),Z1416,Z1416⟩,⟨Z2253,Z7017,Z2253,Z2253⟩,⟨(R u124 Z3034 124),(R Z7790 u128 128),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R Z905 u17 17) u20 20),(R (R Z5111 u14 14) u78 78),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u93 Z1583 93),Z6394,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2458 u16 16),Z7274,(R Z2458 u16 16),(R Z2458 u16 16)⟩,Z3390⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3758,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1148,(R (R Z5465 u39 39) u103 103),Z1148,Z1148⟩,⟨Z1862,Z6771,Z1862,Z1862⟩,⟨(R u49 Z2682 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z379 u16 16),Z4783,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1293 93),(R (R Z5817 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2170,(R Z6916 u128 128),Z2170,Z2170⟩,⟨Z2878,Z7688,Z2878,Z2878⟩⟩,⟨⟨Z564,Z4979,Z564,Z564⟩,⟨Z1451,Z6182,Z1451,Z1451⟩,⟨Z2281,(R (R Z7076 u16 16) u80 80),Z2281,Z2281⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z5138 u14 14) u78 78),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R Z1654 u128 128),Z6466,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2507 113),Z7337,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3496,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u84 Z972 84),(R (R Z5147 u14 14) u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1712,(R Z6490 u128 128),Z1712,Z1712⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7356,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3763,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1161,(R (R Z5487 u39 39) u103 103),Z1161,Z1161⟩,⟨Z1869,(R (R Z6784 u16 16) u80 80),Z1869,Z1869⟩,⟨(R u113 Z2720 113),(R (R Z7465 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z386,(R (R Z4805 u39 39) u103 103),Z386,Z386⟩,⟨Z1311,(R (R Z5834 u39 39) u103 103),Z1311,Z1311⟩,⟨Z2177,(R (R Z6932 u16 16) u80 80),Z2177,Z2177⟩,⟨(R Z2888 u128 128),(R Z7696 u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z573,Z4991,Z573,Z573⟩,⟨(R u84 Z1456 84),Z6202,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u124 Z2288 124),Z7137,(R u124 Z2288 124),(R u124 Z2288 124)⟩,(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1028 84),(R (R Z5182 u14 14) u78 78),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6574,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2555 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3841,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1200,(R (R Z5559 u39 39) u103 103),Z1200,Z1200⟩,⟨Z2030,Z6831,Z2030,Z2030⟩,⟨Z2789,(R (R Z7486 u16 16) u80 80),Z2789,Z2789⟩⟩,⟨⟨(R u65 Z447 65),Z4845,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1357,Z5994,Z1357,Z1357⟩,⟨Z2209,Z6954,Z2209,Z2209⟩,⟨(R (R Z2972 u60 60) u62 62),Z7742,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z606,(R (R Z5059 u14 14) u78 78),Z606,Z606⟩,⟨(R u93 Z1493 93),Z6282,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3618,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1051 29),(R (R Z5260 u39 39) u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1829,Z6666,Z1829,Z1829⟩,⟨(R u113 Z2603 113),(R (R Z7429 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z321,Z3889,Z321,Z321⟩,⟨Z1229,Z5637,Z1229,Z1229⟩,⟨(R (R Z2078 u102 102) u103 103),(R Z6855 u128 128),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R Z2838 u103 103),Z7643,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z511 u78 78),Z4888,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1402,Z6062,Z1402,Z1402⟩,⟨Z2237,Z6994,Z2237,Z2237⟩,⟨Z3012,Z7774,Z3012,Z3012⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5095 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1556 29),(R (R (R Z6345 u16 16) u80 80) u128 128),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2398 45),Z7250,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3689,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1128,Z5430,Z1128,Z1128⟩,⟨Z1851,Z6751,Z1851,Z1851⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R Z7448 u16 16) u80 80),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z354,(R (R Z4758 u14 14) u78 78),Z354,Z354⟩,⟨(R u84 Z1245 84),(R (R Z5728 u39 39) u103 103),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2150,Z6892,Z2150,Z2150⟩,⟨Z2855,Z7667,Z2855,Z2855⟩⟩,⟨⟨Z545,Z4926,Z545,Z545⟩,⟨(R (R Z1439 u20 20) u60 60),Z6130,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R Z2267 u60 60),(R (R Z7038 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3051,Z7806,Z3051,Z3051⟩⟩,⟨⟨(R u84 Z922 84),(R (R (R (R Z5119 u14 14) u39 39) u78 78) u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1594 93),Z6414,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2472,(R (R Z7296 u16 16) u80 80),Z2472,Z2472⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3503,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1016 84),(R (R Z5153 u14 14) u78 78),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1736 u33 33),Z6506,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2525 49),(R Z7376 u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3793,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1172,Z5505,Z1172,Z1172⟩,⟨(R (R (R Z1920 u97 97) u102 102) u103 103),(R (R Z6789 u16 16) u80 80),(R (R (R Z1920 u97 97) u102 102) u103 103),(R (R (R Z1920 u97 97) u102 102) u103 103)⟩,⟨(R u38 Z2744 38),(R (R Z7471 u16 16) u80 80),(R u38 Z2744 38),(R u38 Z2744 38)⟩⟩,⟨⟨Z395,Z4816,Z395,Z395⟩,⟨Z1322,Z5859,Z1322,Z1322⟩,⟨Z2182,(R (R Z6936 u16 16) u80 80),Z2182,Z2182⟩,⟨(R Z2892 u128 128),(R Z7704 u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z580,Z5006,Z580,Z580⟩,⟨(R u29 Z1468 29),(R Z6229 u128 128),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2299 45),(R (R Z7173 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3579,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1032 84),(R (R Z5214 u39 39) u103 103),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6594,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2575,(R (R Z7416 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z285,Z3857,Z285,Z285⟩,⟨Z1205,Z5583,Z1205,Z1205⟩,⟨(R u38 Z2044 38),Z6840,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R Z2810 u39 39),Z7525,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z481 u14 14),Z4855,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1370,Z6014,Z1370,Z1370⟩,⟨Z2217,Z6964,Z2217,Z2217⟩,⟨(R u126 Z2979 126),Z7749,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z5063 u14 14) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z6302 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,(R (R Z7195 u16 16) u80 80),Z2329,Z2329⟩,Z3272⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1082 93),Z5276,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1833,(R Z6710 u128 128),Z1833,Z1833⟩,⟨(R u113 Z2613 113),(R (R (R Z7433 u16 16) u80 80) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z331,Z4740,Z331,Z331⟩,⟨(R u84 Z1233 84),Z5657,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R Z2082 u102 102),(R Z6862 u128 128),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2842,Z7647,Z2842,Z2842⟩⟩,⟨⟨Z519,(R (R Z4907 u14 14) u78 78),Z519,Z519⟩,⟨Z1408,Z6078,Z1408,Z1408⟩,⟨Z2242,Z7001,Z2242,Z2242⟩,⟨(R u124 Z3026 124),Z7778,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z5102 u14 14) u78 78),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1566 29),Z6358,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2420 109),(R Z7256 u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3352⟩⟩,⟨⟨⟨Z141,Z3724,Z141,Z141⟩,⟨Z1139,Z5439,Z1139,Z1139⟩,⟨Z1855,Z6756,Z1855,Z1855⟩,⟨(R u124 Z2665 124),(R (R (R Z7452 u16 16) u80 80) u128 128),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z360,(R (R Z4767 u14 14) u78 78),Z360,Z360⟩,⟨(R u29 Z1255 29),Z5739,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2157,(R (R Z6902 u16 16) u80 80),Z2157,Z2157⟩,⟨Z2860,Z7673,Z2860,Z2860⟩⟩,⟨⟨Z555,Z4936,Z555,Z555⟩,⟨(R u124 Z1443 124),Z6146,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2272,(R (R Z7069 u16 16) u80 80),Z2272,Z2272⟩,⟨(R u124 Z3086 124),Z7823,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z926,(R (R Z5126 u14 14) u78 78),Z926,Z926⟩,⟨(R Z1627 u16 16),Z6434,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z7300 u16 16) u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨Z35,Z3528,Z35,Z35⟩,⟨(R u84 Z1020 84),(R (R (R (R Z5167 u14 14) u39 39) u78 78) u103 103),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1761 u97 97) u102 102),Z6538,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R u49 Z2530 49),(R (R Z7399 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3799,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1184,(R (R Z5524 u39 39) u103 103),Z1184,Z1184⟩,⟨(R u38 Z1936 38),Z6820,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2764,(R (R Z7475 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z402,Z4822,Z402,Z402⟩,⟨Z1341,Z5958,Z1341,Z1341⟩,⟨Z2186,(R (R Z6940 u16 16) u80 80),Z2186,Z2186⟩,⟨(R u113 Z2927 113),(R Z7722 u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z5029 u39 39) u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1483 29),Z6242,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2312 45),Z7177,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1036 84),Z5235,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1821,Z6614,Z1821,Z1821⟩,⟨(R u49 Z2579 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3875,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1215,Z5601,Z1215,Z1215⟩,⟨Z2049,Z6844,Z2049,Z2049⟩,⟨Z2820,Z7590,Z2820,Z2820⟩⟩,⟨⟨Z499,Z4862,Z499,Z499⟩,⟨Z1383,Z6030,Z1383,Z1383⟩,⟨Z2223,Z6973,Z2223,Z2223⟩,⟨(R u124 Z2986 124),Z7754,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z5069 u14 14) u78 78),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z6318 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7200 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,(R (R Z3290 u60 60) u62 62)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1107,(R (R Z5291 u39 39) u103 103),Z1107,Z1107⟩,⟨Z1837,Z6721,Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z343,Z4747,Z343,Z343⟩,⟨Z1237,(R (R Z5683 u39 39) u103 103),Z1237,Z1237⟩,⟨(R u109 Z2110 109),(R Z6868 u128 128),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2847,Z7653,Z2847,Z2847⟩⟩,⟨⟨Z531,(R (R Z4911 u14 14) u78 78),Z531,Z531⟩,⟨Z1412,(R Z6098 u128 128),Z1412,Z1412⟩,⟨Z2247,Z7013,Z2247,Z2247⟩,⟨(R u124 Z3031 124),Z7785,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z776,(R (R (R (R Z5107 u14 14) u39 39) u78 78) u103 103),Z776,Z776⟩,⟨(R u93 Z1580 93),Z6378,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2452,Z7266,Z2452,Z2452⟩,Z3359⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3735,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1144,(R (R Z5456 u39 39) u103 103),Z1144,Z1144⟩,⟨Z1859,Z6767,Z1859,Z1859⟩,⟨(R u124 (R u84 Z2672 84) 124),(R (R Z7456 u16 16) u80 80),(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z369,Z4773,Z369,Z369⟩,⟨(R u93 Z1286 93),Z5773,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2162,Z6909,Z2162,Z2162⟩,⟨Z2870,Z7678,Z2870,Z2870⟩⟩,⟨⟨Z561,Z4968,Z561,Z561⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6170,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2277,(R (R Z7073 u16 16) u80 80),Z2277,Z2277⟩,⟨(R u124 Z3093 124),(R Z7836 u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z936,(R (R Z5131 u14 14) u78 78),Z936,Z936⟩,⟨(R Z1631 u16 16),Z6454,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2492 49),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3540,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1024 84),(R (R Z5173 u14 14) u78 78),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6558,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 Z2550 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3825,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1196,Z5538,Z1196,Z1196⟩,⟨(R u38 Z1945 38),Z6825,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u126 Z2775 126),(R (R Z7481 u16 16) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u1 Z408 1),Z4834,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1353,Z5974,Z1353,Z1353⟩,⟨Z2197,(R (R (R Z6945 u16 16) u80 80) u128 128),Z2197,Z2197⟩,⟨Z2946,Z7736,Z2946,Z2946⟩⟩,⟨⟨Z595,Z5041,Z595,Z595⟩,⟨(R u93 Z1487 93),Z6262,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2317 109),Z7182,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3234⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1040 84),Z5248,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1825,Z6642,Z1825,Z1825⟩,⟨(R u49 Z2589 49),(R (R Z7425 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z305,Z3883,Z305,Z305⟩,⟨(R Z1224 u20 20),(R (R Z5627 u39 39) u103 103),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2074,Z6849,Z2074,Z2074⟩,⟨(R Z2834 u103 103),Z7623,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4878 u39 39) u103 103),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1391,Z6046,Z1391,Z1391⟩,⟨Z2232,Z6977,Z2232,Z2232⟩,⟨(R u126 Z2990 126),(R Z7762 u128 128),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5090 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z6334 u16 16) u80 80),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2385 45),Z7240,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,Z5302,Z1114,Z1114⟩,⟨Z1847,(R Z6730 u128 128),Z1847,Z1847⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z7444 u16 16) u80 80),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4754 u14 14) u78 78),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1241,(R (R Z5709 u39 39) u103 103),Z1241,Z1241⟩,⟨(R u109 Z2122 109),(R Z6873 u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2851,(R Z7659 u128 128),Z2851,Z2851⟩⟩,⟨⟨Z541,(R (R Z4917 u14 14) u78 78),Z541,Z541⟩,⟨Z1419,Z6114,Z1419,Z1419⟩,⟨Z2255,(R Z7021 u128 128),Z2255,Z2255⟩,⟨(R u124 Z3035 124),(R Z7793 u128 128),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z5114 u14 14) u78 78),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u93 Z1590 93),(R Z6398 u128 128),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2459 u16 16),(R Z7277 u128 128),(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3395⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3759,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1154,Z5469,Z1154,Z1154⟩,⟨Z1863,Z6773,Z1863,Z1863⟩,⟨(R u113 Z2708 113),(R (R (R Z7460 u16 16) u80 80) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z380,Z4799,Z380,Z380⟩,⟨(R u93 Z1299 93),(R (R Z5819 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2171,(R (R Z6917 u16 16) u80 80),Z2171,Z2171⟩,⟨Z2879,Z7689,Z2879,Z2879⟩⟩,⟨⟨Z565,(R (R Z4983 u39 39) u103 103),Z565,Z565⟩,⟨(R u124 Z1452 124),Z6186,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2282 124),(R (R Z7077 u16 16) u80 80),(R u124 Z2282 124),(R u124 Z2282 124)⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨(R u84 Z967 84),(R (R (R (R Z5140 u14 14) u39 39) u78 78) u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6470,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2508 113),Z7344,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3489⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33654 ok33654)
